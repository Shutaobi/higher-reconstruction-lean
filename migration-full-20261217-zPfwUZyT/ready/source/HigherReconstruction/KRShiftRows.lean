import HigherReconstruction.KPPair
import Mathlib.LinearAlgebra.Basis.VectorSpace
import HigherReconstruction.DiagonalSelectedActualLabels
import HigherReconstruction.DiagonalSelectedShiftMarks

/-! Coordinates on the original category of the two selected objects and
their actual shifts. The H⁰ unit is included as a basis vector at every
slot. We use all integral shifts here; a finite layout reads only the
finitely many it needs. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation HHBarMap
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
  (S : ShiftRows D E T)

abbrev Slot := Bool × ULift.{u} ℤ

def orig (x : Slot.{u}) : Slot.{u} := (x.1,⟨0⟩)

def labels : SelectedShifts D E T Slot.{u} where
  obj i := S.obj i.1 i.2.down
  side i := i.1
  shift i := i.2.down
  shifted i := by
    have eq : (if i.1 then T else E) = anchor E T i.1 := by
      cases hi : i.1 <;> rfl
    rw [eq]
    exact (S.shift i.1 i.2.down).split_mark
  originE := (false,⟨0⟩)
  originT := (true,⟨0⟩)
  atE := S.mark false
  atT := S.mark true

/-- Row i, column j represents a categorical map j→i. Reading path
letters left to right therefore keeps table multiplication a∘b on the
two diagonal dg algebras, instead of replacing those by opposites. -/
def matrixIncidence : Incidence S.labels.Label Slot.{u} where
  source a := a.1.2
  target a := a.1.1

theorem exact_shift (x : Slot.{u}) :
    D.dg.Shift (S.labels.obj x) (S.labels.obj (orig x)) x.2.down := by
  change D.dg.Shift (S.obj x.1 x.2.down) (S.obj x.1 0) x.2.down
  rw [S.mark]
  exact S.shift _ _

theorem with_unit {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (v : V) (hv : v ≠ 0) :
    ∃ B : Module.Basis (Fin (Module.finrank k V)) k V, v ∈ Set.range B := by
  let a : LinearIndepOn k id {v} := LinearIndepOn.singleton k hv
  let U := a.extend (Set.subset_univ _)
  let b := Module.Basis.extend a
  letI : Fintype U := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let e : U ≃ Fin (Module.finrank k V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e,?_⟩
  rw [Module.Basis.range_reindex]
  exact ⟨⟨v,Module.Basis.subset_extend a (Set.mem_singleton v)⟩,Module.Basis.extend_apply_self _ _⟩

abbrev space (i j : Slot.{u}) (n : ℤ) := D.dg.Hom (S.labels.obj j) (S.labels.obj i) n

abbrev rankIdx (i j : Slot.{u}) (n : ℤ) := Fin (Module.finrank k (S.space i j n))

theorem slot_basis (i j : Slot.{u}) (n : ℤ) :
    ∃ B : Module.Basis (S.rankIdx i j n) k (S.space i j n),
      ∀ v : S.space i j n, i = j → n = 0 →
        HEq v (D.dg.ident (S.labels.obj i)) → v ∈ Set.range B := by
  haveI : FiniteDimensional k (S.space i j n) := S.finite j.1 j.2.down i.1 i.2.down n
  by_cases eq : i = j ∧ n = 0
  · obtain ⟨he,hn⟩ := eq
    subst j
    subst n
    obtain ⟨B,hB⟩ := with_unit (k:=k) (D.dg.ident (S.labels.obj i)) (S.alive i.1 i.2.down)
    exact ⟨B,fun _ _ _ h => (eq_of_heq h).symm ▸ hB⟩
  · exact ⟨Module.finBasis k _,fun _ h h' _ => False.elim (eq ⟨h,h'⟩)⟩

def basis (i j : Slot.{u}) (n : ℤ) : Module.Basis (S.rankIdx i j n) k (S.space i j n) :=
  (S.slot_basis i j n).choose

theorem includes_id (i : Slot.{u}) :
    D.dg.ident (S.labels.obj i) ∈ Set.range (S.basis i i 0) :=
  (S.slot_basis i i 0).choose_spec _ rfl rfl HEq.rfl

#print axioms Slot
#print axioms orig
#print axioms space
#print axioms rankIdx
#print axioms basis
#print axioms labels
#print axioms matrixIncidence
#print axioms exact_shift
#print axioms with_unit
#print axioms slot_basis
#print axioms includes_id
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

/-! Actual coordinates are supported on the correct blocks; in particular
the chosen identities really are distinct unit vectors at distinct slots. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 4800
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
  (S : ShiftRows D E T)

def place (i j : Slot.{u}) (n : ℤ) : S.rankIdx i j n ↪ S.labels.Label where
  toFun a := ⟨(j,i),n,a⟩
  inj' := by
    intro a b e
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2

def row (i j : Slot.{u}) (n : ℤ) (x : S.space i j n) : Letters k S.labels.Label :=
  Finsupp.embDomain (S.place i j n) ((S.basis i j n).repr x)

theorem row_inj (i j : Slot.{u}) (n : ℤ) : Function.Injective (S.row i j n) :=
  (Finsupp.embDomain_injective (S.place i j n)).comp (S.basis i j n).repr.injective

theorem typed (i j : Slot.{u}) (n : ℤ) (x : S.space i j n) :
    ∀ a ∈ (S.row i j n x).support,
      (S.matrixIncidence.source a = i ∧ S.matrixIncidence.target a = j) ∧
        S.labels.degree a = n-1 := by
  intro a ha
  rw [row,Finsupp.support_embDomain] at ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp ha
  exact ⟨⟨rfl,rfl⟩,rfl⟩

def unitLabel (i : Slot.{u}) : S.labels.Label :=
  S.place i i 0 (S.includes_id i).choose

theorem unit_at (i : Slot.{u}) :
    S.row i i 0 (D.dg.ident (S.labels.obj i)) = Finsupp.single (S.unitLabel i) 1 := by
  have hr : ((S.basis i i 0).repr (D.dg.ident (S.labels.obj i))) =
      Finsupp.single (S.includes_id i).choose 1 :=
    (congrArg (S.basis i i 0).repr (S.includes_id i).choose_spec.symm).trans
      (Module.Basis.repr_self _ _)
  rw [row,hr,Finsupp.embDomain_single]
  rfl

theorem unit_inj : Function.Injective S.unitLabel := by
  intro i j he
  exact congrArg S.matrixIncidence.source he

variable (m : Ops k S.labels.Label)

/-- The arity-two rule of cohomological transfer in this chosen basis.
The suspension sign is part of the formula, as in HHCOSHomRaw.binary.
No graded inverse, unit row, or shift compatibility is postulated. -/
def Binary : Prop :=
  ∀ (i j l : Slot.{u}) (p q n : ℤ) (eq : p+q=n)
    (a : S.space i j p) (b : S.space j l q),
    evaluate m [] [S.row i j p a,S.row j l q b] =
      koszulSign k (p-1) • S.row i l n (D.dg.comp eq a b)

theorem unary_zero (h : ContactDescent.Small.Minimal S.labels.degree m) (a : Letters k S.labels.Label) :
    evaluate m [] [a] = 0 := by
  change Finsupp.linearCombination k (fun i => m [i]) a = 0
  have e : (fun i => m [i]) = 0 := funext h.unary
  rw [e]
  simp

#print axioms place
#print axioms row
#print axioms unitLabel
#print axioms row_inj
#print axioms typed
#print axioms unit_at
#print axioms unit_inj
#print axioms Binary
#print axioms unary_zero
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

/-! Signed shift marks for the chosen operation table, in its actual
suspension convention. No inverse-pair or shift signs are supplied. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4900
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
  (S : ShiftRows D E T)

def negBit (n : ℤ) : Bool := decide (n % 2 ≠ 0)

theorem bit (k : Type u) [Field k] (n : ℤ) :
    koszulSign k n = if negBit n then (-1:k) else 1 := by
  by_cases h : n % 2 = 0 <;> simp [koszulSign,negBit,h]

def shiftRow (i : Slot.{u}) : ShiftMark k S.labels.Label where
  there := S.row (orig i) i i.2.down (S.exact_shift i).choose
  back := S.row i (orig i) (-i.2.down) (S.exact_shift i).choose_spec.choose
  unitSource := S.row (orig i) (orig i) 0 (D.dg.ident _)
  unitTarget := S.row i i 0 (D.dg.ident _)

theorem shift_units (i : Slot.{u}) :
    (S.shiftRow i).unitSource = Finsupp.single (S.unitLabel (orig i)) 1 ∧
    (S.shiftRow i).unitTarget = Finsupp.single (S.unitLabel i) 1 :=
  ⟨S.unit_at _,S.unit_at _⟩

theorem valid {m : Ops k S.labels.Label} (hm : ContactDescent.Small.Minimal S.labels.degree m)
    (h : S.Binary m) (i : Slot.{u}) :
    (S.shiftRow i).Valid S.matrixIncidence S.labels.degree (orig i) i i.2.down
      (negBit (i.2.down-1)) (negBit (-i.2.down-1)) m := by
  unfold Binary at h
  let a := (S.exact_shift i).choose
  let b := (S.exact_shift i).choose_spec.choose
  have e : D.dg.comp (neg_add_cancel i.2.down) b a = D.dg.ident (S.labels.obj i) :=
    (S.exact_shift i).choose_spec.choose_spec.1
  have f : D.dg.comp (add_neg_cancel i.2.down) a b = D.dg.ident (S.labels.obj (orig i)) :=
    (S.exact_shift i).choose_spec.choose_spec.2
  refine ⟨S.typed _ _ _ a,S.typed _ _ _ b,S.typed (orig i) (orig i) 0 (D.dg.ident _),
    S.typed i i 0 (D.dg.ident _),S.unary_zero m hm _,S.unary_zero m hm _,?_,?_⟩
  · change evaluate m [] [S.row (orig i) i i.2.down a,S.row i (orig i) (-i.2.down) b] = _
    rw [h _ _ _ _ _ 0 (add_neg_cancel i.2.down) a b,f,bit]
    rfl
  · change evaluate m [] [S.row i (orig i) (-i.2.down) b,S.row (orig i) i i.2.down a] = _
    rw [h _ _ _ _ _ 0 (neg_add_cancel i.2.down) b a,e,bit]
    rfl

/-- All slots, including unused padding, in one finite twisted presentation.
A second layout can reuse precisely these same rows. -/
theorem valid_layout {m : Ops k S.labels.Label} (hm : ContactDescent.Small.Minimal S.labels.degree m)
    (h : S.Binary m) {N : ℕ} (L : Layout Slot.{u} N) (mark : ∀ x, L.shift x = x.2.down) :
    ∃ (W : Fin 4 × Fin N → ShiftMark k S.labels.Label)
      (sx sy : Fin 4 × Fin N → Bool),
      (∀ a, (W a).Valid S.matrixIncidence S.labels.degree
        (orig (L.atSlot a.1 a.2)) (L.atSlot a.1 a.2) (L.shift (L.atSlot a.1 a.2))
        (sx a) (sy a) m) ∧
      ∀ a, (W a).unitSource = Finsupp.single (S.unitLabel (orig (L.atSlot a.1 a.2))) 1 ∧
        (W a).unitTarget = Finsupp.single (S.unitLabel (L.atSlot a.1 a.2)) 1 := by
  refine ⟨fun a => S.shiftRow (L.atSlot a.1 a.2),
    fun a => negBit ((L.atSlot a.1 a.2).2.down-1),
    fun a => negBit (-(L.atSlot a.1 a.2).2.down-1),?_,fun a => S.shift_units _⟩
  intro a
  rw [mark]
  exact S.valid hm h _

#print axioms negBit
#print axioms bit
#print axioms shiftRow
#print axioms shift_units
#print axioms valid
#print axioms valid_layout
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
