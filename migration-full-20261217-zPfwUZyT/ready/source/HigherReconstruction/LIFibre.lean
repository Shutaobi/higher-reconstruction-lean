import HigherReconstruction.LIRaw

/-! The literal integer-graded diagonal of the native cochain alphabet
is a coordinate chart on the actual assembled endomorphism complex. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable (i : Slot.{u})

def pack : (Σ n : ℤ, IX S i i n) → Cut S i := fun a => diag S i a.1 a.2

theorem pack_bij : Function.Bijective (pack S i) := by
  constructor
  · rintro ⟨n,a⟩ ⟨m,b⟩ h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · intro a
    obtain ⟨n,x,rfl⟩ := all_diag S i a
    exact ⟨⟨n,x⟩,rfl⟩

def address : Cut S i ≃ (Σ n : ℤ, IX S i i n) :=
  (Equiv.ofBijective (pack S i) (pack_bij S i)).symm

def cornerRepr : Letters k (Cut S i) ≃ₗ[k] (Π₀ n, IX S i i n →₀ k) :=
  (Finsupp.domLCongr (address S i)).trans (sigmaFinsuppLequivDFinsupp k)

def view : Letters k (Cut S i) ≃ₗ[k] (Π₀ n, (Ch S i i).X n) :=
  (cornerRepr S i).trans
    (DFinsupp.mapRange.linearEquiv (fun n => (B S i i n).repr.symm))

theorem view_coeff (x : Letters k (Cut S i)) (n : ℤ) (a : IX S i i n) :
    (B S i i n).repr ((view S i x) n) a = x (diag S i n a) := by
  have e : (view S i x) n = (B S i i n).repr.symm ((cornerRepr S i x) n) := rfl
  rw [e,LinearEquiv.apply_symm_apply]
  rfl

def narrow (n : ℤ) (x : (Ch S i i).X n) : Letters k (Cut S i) :=
  restrictRow (inc S) i i (encode S i i n x)

theorem narrow_whole (n : ℤ) (x : (Ch S i i).X n) :
    Corner.letters (inc S) i (narrow S i n x) = encode S i i n x :=
  Corner.read (inc S) (inc S) i (fun _ => encode S i i n x)
    (fun _ a ha => (encode_typed S i i n x a ha).1) []

theorem narrow_view (n : ℤ) (x : (Ch S i i).X n) :
    view S i (narrow S i n x) = DFinsupp.single n x := by
  apply DFinsupp.ext
  intro r
  apply (B S i i r).repr.injective
  apply Finsupp.ext
  intro b
  rw [view_coeff]
  change encode S i i n x (pos S i i r b) = _
  rw [encode]
  by_cases h : r = n
  · subst r
    rw [DFinsupp.single_eq_same,Finsupp.embDomain_apply]
  · have e : pos S i i r b ∉ Set.range (pos S i i n) := by
      rintro ⟨a,ha⟩
      exact h (congrArg (fun x : Letter S => x.2.1) ha).symm
    rw [Finsupp.embDomain_notin_range _ _ _ e,DFinsupp.single_eq_of_ne h,map_zero,Finsupp.zero_apply]

theorem narrow_atom (n : ℤ) (a : IX S i i n) :
    narrow S i n (B S i i n a) = Finsupp.single (diag S i n a) 1 := by
  apply Corner.letters_inj (inc S) i
  rw [narrow_whole,encode_atom,Corner.letters,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

#print axioms pack
#print axioms pack_bij
#print axioms address
#print axioms cornerRepr
#print axioms view
#print axioms view_coeff
#print axioms narrow
#print axioms narrow_whole
#print axioms narrow_view
#print axioms narrow_atom
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
