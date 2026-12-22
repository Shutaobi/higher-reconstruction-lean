import HigherReconstruction.DiagonalBRTVFoldPointPieces31

/-! Exterior-cardinality support in the actual Laurent frame and the
actual Fold coordinates. The ordinary Koszul factorization sends
vectors of cardinality at least q into those of cardinality at least
q-1; this is the invariance of the high-cardinality Tate kernel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian CompletedDiagonalOperators CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalRect DiagonalMixed ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I : Type u} [Field k] [Fintype I]

def pointHighSlots31 (q : ℤ) (x : Space k I) : Prop :=
  ∀ i : Leg I, len I i < q → (exteriorPiBasis (Target k I) I).repr x i = 0

private theorem pointHighSlots31_weaken {a b : ℤ} {x : Space k I} (h : a ≤ b)
    (hx : pointHighSlots31 b x) : pointHighSlots31 a x :=
  fun i hi => hx i (lt_of_lt_of_le hi h)

private theorem pointHighSlots31_add {q : ℤ} {x y : Space k I}
    (hx : pointHighSlots31 q x) (hy : pointHighSlots31 q y) : pointHighSlots31 q (x+y) := by
  intro i hi
  rw [map_add, Finsupp.add_apply, hx i hi, hy i hi, add_zero]

private theorem pointHighSlots31_smul {q : ℤ} {x : Space k I}
    (hx : pointHighSlots31 q x) (a : Target k I) : pointHighSlots31 q (a • x) := by
  intro i hi
  rw [map_smul, Finsupp.smul_apply, hx i hi, smul_zero]

private theorem pointHighSlots31_map (L : Module.End (Target k I) (Space k I)) (t q : ℤ)
    (hL : ∀ i j : Leg I, len I i ≠ len I j+t → coeffs L i j = 0)
    (x : Space k I) (hx : pointHighSlots31 q x) :
    pointHighSlots31 (q+t) (L x) := by
  classical
  intro i hi
  change (exteriorPiBasis (Target k I) I).repr (L x) i = 0
  conv_lhs => rw [← (exteriorPiBasis (Target k I) I).sum_repr x]
  rw [map_sum, map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, map_smul, Finsupp.smul_apply]
  change (exteriorPiBasis (Target k I) I).repr x j • coeffs L i j = 0
  by_cases hj : len I j < q
  · rw [hx j hj, zero_smul]
  · rw [hL i j (by omega), smul_zero]

theorem pointHighSlots31_contract (q : ℤ) (x : Space k I) (hx : pointHighSlots31 q x) :
    pointHighSlots31 (q-1) (pointContract31 x) :=
  pointHighSlots31_map pointContract31 (-1) q
    (fun i j h => pointContract31_slot i j (by omega)) x hx

theorem pointHighSlots31_wedge (b : I → P k I) (q : ℤ) (x : Space k I)
    (hx : pointHighSlots31 q x) : pointHighSlots31 (q+1) (pointWedge31 b x) :=
  pointHighSlots31_map (pointWedge31 b) 1 q (pointWedge31_slot b) x hx

private theorem pointHighSlots31_D (b : I → P k I) (q : ℤ) (x : Space k I)
    (hx : pointHighSlots31 q x) : pointHighSlots31 (q-1) (DiagonalOrdinary.D b x) := by
  change pointHighSlots31 (q-1) (pointContract31 x + pointWedge31 b x)
  exact pointHighSlots31_add (pointHighSlots31_contract q x hx)
    (pointHighSlots31_weaken (by omega) (pointHighSlots31_wedge b q x hx))

variable {F : P k I} {b : I → P k I} (hb : Splits F b)

theorem foldPointHigh31_iff (n q : ℤ) (x : (point hb).obj.part n) :
    pointHighSlots31 q x.val ↔
      ∀ j : Fold.Row (point hb) n, len I j.val < q → Fold.read (point hb) n x j = 0 := by
  constructor
  · intro hx j hj
    change (exteriorPiBasis (Target k I) I).repr x.val j.val ((n+len I j.val)/2) = 0
    rw [hx j.val hj, Finsupp.zero_apply]
  · intro hx i hi
    have hwt := Fold.weight (point hb) n x i
    change Mono (n+len I i) ((exteriorPiBasis (Target k I) I).repr x.val i) at hwt
    by_cases h : 2*((n+len I i)/2) = n+len I i
    · have hc := hx (⟨i,h⟩ : Fold.Row (point hb) n) hi
      change (exteriorPiBasis (Target k I) I).repr x.val i ((n+len I i)/2) = 0 at hc
      change (exteriorPiBasis (Target k I) I).repr x.val i = 0
      rw [hwt.pack, hc, AddMonoidAlgebra.single_zero]
    · exact hwt.odd_zero h

theorem foldPointHigh31_d₁ (q : ℤ) (x : (point hb).obj.part (-1))
    (hx : pointHighSlots31 q x.val) :
    pointHighSlots31 (q-1) (Fold.d₁ (point hb) x).val :=
  pointHighSlots31_D b q x.val hx

theorem foldPointHigh31_d₀ (q : ℤ) (x : (point hb).obj.part 0)
    (hx : pointHighSlots31 q x.val) :
    pointHighSlots31 (q-1) (Fold.d₀ (point hb) x).val :=
  pointHighSlots31_smul (pointHighSlots31_D b q x.val hx)
    (AddMonoidAlgebra.single (-1) (1 : P k I) : Target k I)

#print axioms pointHighSlots31_contract
#print axioms pointHighSlots31_wedge
#print axioms foldPointHigh31_iff
#print axioms foldPointHigh31_d₁
#print axioms foldPointHigh31_d₀
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
