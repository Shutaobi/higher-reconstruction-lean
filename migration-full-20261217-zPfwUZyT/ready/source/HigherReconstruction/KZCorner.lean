import HigherReconstruction.KRShiftRows
import HigherReconstruction.KQAssembled
import Mathlib.Data.Finsupp.ToDFinsupp
/-! Mark the actual assembled dg end by the diagonal of the very same
countable homogeneous basis used on the common category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation HHBarMap
open HHPrimitive HHPrimitive.COS
open scoped Classical
universe u v
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5250
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T) (i : Slot.{u})

abbrev Cut := HomLabel S.matrixIncidence i i
def diagonal (n : ℤ) (a : S.rankIdx i i n) : S.Cut i :=
  ⟨S.place i i n a,rfl,rfl⟩

def pack : (Σ n : ℤ, S.rankIdx i i n) → S.Cut i :=
  fun a => ⟨⟨(i,i),a⟩,rfl,rfl⟩

theorem pack_bij : Function.Bijective (S.pack i) := by
  constructor
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨⟨x,y⟩,n,a⟩,e,f⟩
    change y = i at e
    change x = i at f
    subst x
    subst y
    exact ⟨⟨n,a⟩,rfl⟩

def address : S.Cut i ≃ (Σ n : ℤ, S.rankIdx i i n) :=
  (Equiv.ofBijective (S.pack i) (S.pack_bij i)).symm

def cornerRepr : Letters k (S.Cut i) ≃ₗ[k] (Π₀ n, S.rankIdx i i n →₀ k) :=
  (Finsupp.domLCongr (S.address i)).trans (sigmaFinsuppLequivDFinsupp k)

def readEnd : Letters k (S.Cut i) ≃ₗ[k] (Π₀ n, S.space i i n) :=
  (S.cornerRepr i).trans
    (DFinsupp.mapRange.linearEquiv (fun n => (S.basis i i n).repr.symm))

theorem read_coeff (x : Letters k (S.Cut i)) (n : ℤ) (a : S.rankIdx i i n) :
    (S.basis i i n).repr ((S.readEnd i x) n) a = x (S.diagonal i n a) := by
  have e : (S.readEnd i x) n = (S.basis i i n).repr.symm ((S.cornerRepr i x) n) := rfl
  rw [e,LinearEquiv.apply_symm_apply]
  rfl

theorem read_single (n : ℤ) (a : S.rankIdx i i n) :
    S.readEnd i (Finsupp.single (S.diagonal i n a) 1) =
      DFinsupp.single n (S.basis i i n a) := by
  apply DFinsupp.ext
  intro r
  apply (S.basis i i r).repr.injective
  apply Finsupp.ext
  intro b
  rw [S.read_coeff]
  by_cases h : r = n
  · subst r
    have hin : Function.Injective (S.diagonal i n) :=
      fun _ _ h => (S.place i i n).injective (congrArg Subtype.val h)
    rw [DFinsupp.single_eq_same,Module.Basis.repr_self,Finsupp.single_apply_left hin]
  · have e : S.diagonal i n a ≠ S.diagonal i r b := by
      intro q
      exact h (congrArg (fun x : S.Cut i => x.val.2.1) q).symm
    rw [DFinsupp.single_eq_of_ne h,map_zero,Finsupp.single_apply,if_neg e,Finsupp.zero_apply]

def unitCut : S.Cut i := ⟨S.unitLabel i,rfl,rfl⟩

theorem read_unit :
    S.readEnd i (Finsupp.single (S.unitCut i) 1) =
      DFinsupp.single 0 (D.dg.ident (S.labels.obj i)) := by
  have p := S.read_single i 0 (S.includes_id i).choose
  rw [(S.includes_id i).choose_spec] at p
  exact p

#print axioms Cut
#print axioms diagonal
#print axioms pack
#print axioms pack_bij
#print axioms address
#print axioms cornerRepr
#print axioms readEnd
#print axioms read_coeff
#print axioms read_single
#print axioms unitCut
#print axioms read_unit
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
