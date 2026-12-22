import D5GeoKMAdjacent34ResidualOverlap

/-!
Direct ring map on the central A234 triple, from the actual A₄ localized
at p₄ℓ₃ to A₂ localized at q₂ℓ₃. The source has two variables, unlike
the last pivot in A345. It is defined by the original extreme coordinate
formulas before comparison with any through-A₃ map.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

local instance a234DirectSecondRing : CommRing (Adjacent c i) :=
  Ideal.Quotient.commRing (adjacentIdeal c i)
local instance a234DirectSecondModule : Module (Adjacent c i) (Adjacent c i) :=
  @Semiring.toModule (Adjacent c i) (Ideal.Quotient.semiring (adjacentIdeal c i))
local instance a234DirectSecondAction : DistribMulAction (Adjacent c i) (Adjacent c i) :=
  (a234DirectSecondModule c i).toDistribMulAction
local instance a234DirectFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a234DirectFourthModule : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a234DirectFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a234DirectFourthModule c i).toDistribMulAction

abbrev a234DirectDen2 : Adjacent c i :=
  adjacentQ c i * adjacentScalar c i (headFactor c i 2)
abbrev a234DirectDen4 : FourthPivot c i :=
  fourthPivotP c i * fourthPivotScalar c i (headFactor c i 2)
abbrev A234DirectFrom2 := Localization.Away (a234DirectDen2 c i)
abbrev A234DirectFrom4 := Localization.Away (a234DirectDen4 c i)

def a234DirectOpen2 : Adjacent c i →+* A234DirectFrom2 c i := algebraMap _ _
def a234DirectOpen4 : FourthPivot c i →+* A234DirectFrom4 c i := algebraMap _ _
def a234DirectC2 : VChart c i →+* A234DirectFrom2 c i :=
  (a234DirectOpen2 c i).comp (adjacentScalar c i)
def a234DirectI2 : A234DirectFrom2 c i :=
  IsLocalization.Away.invSelf (S := A234DirectFrom2 c i) (a234DirectDen2 c i)

theorem a234DirectUnit2 :
    a234DirectOpen2 c i (a234DirectDen2 c i) * a234DirectI2 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A234DirectFrom2 c i) (a234DirectDen2 c i)

def a234DirectQ4Value : A234DirectFrom2 c i :=
  a234DirectOpen2 c i (a234DirectDen2 c i) * a234DirectC2 c i (headFactor c i 3)

private def a234DirectVar : Bool → A234DirectFrom2 c i
  | false => a234DirectI2 c i
  | true => a234DirectQ4Value c i

private def a234DirectEval : MvPolynomial Bool (VChart c i) →+* A234DirectFrom2 c i :=
  MvPolynomial.eval₂Hom (a234DirectC2 c i) (a234DirectVar c i)

private theorem a234DirectEval_C (a : VChart c i) :
    a234DirectEval c i (MvPolynomial.C a) = a234DirectC2 c i a := by
  simp only [a234DirectEval, MvPolynomial.eval₂Hom_C]

private theorem a234DirectEval_X (j : Bool) :
    a234DirectEval c i (MvPolynomial.X j) = a234DirectVar c i j := by
  simp only [a234DirectEval, MvPolynomial.eval₂Hom_X']

private theorem a234DirectEval_kills : fourthPivotIdeal c i ≤ RingHom.ker (a234DirectEval c i) := by
  let l2 := headFactor c i 1
  let l3 := headFactor c i 2
  let l4 := headFactor c i 3
  let m := 2 * headFactor c i 0
  let g := a234DirectOpen2 c i
  let f := a234DirectC2 c i
  let D := a234DirectDen2 c i
  let J := a234DirectI2 c i
  have hP : adjacentP c i * adjacentQ c i = adjacentScalar c i l2 := by
    apply sub_eq_zero.mp
    change adjacentMk c i (MvPolynomial.X false) * adjacentMk c i (MvPolynomial.X true) -
      adjacentMk c i (MvPolynomial.C l2) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [l2]))
  have hY : adjacentScalar c i (headYPrime c i) =
      adjacentQ c i * adjacentScalar c i (nextTail c i) := by
    apply sub_eq_zero.mp
    change adjacentMk c i (MvPolynomial.C (headYPrime c i)) -
      adjacentMk c i (MvPolynomial.X true) * adjacentMk c i (MvPolynomial.C (nextTail c i)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hX : adjacentScalar c i (headXPrime c i) + adjacentScalar c i m * adjacentP c i = 0 := by
    change adjacentMk c i (MvPolynomial.C (headXPrime c i)) +
      adjacentMk c i (MvPolynomial.C m) * adjacentMk c i (MvPolynomial.X false) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [m]))
  have hp : g (adjacentP c i) * g D = f l2 * f l3 := by
    change g (adjacentP c i) * g (adjacentQ c i * adjacentScalar c i l3) =
      g (adjacentScalar c i l2) * g (adjacentScalar c i l3)
    rw [g.map_mul (adjacentQ c i) (adjacentScalar c i l3), ← mul_assoc,
      ← g.map_mul (adjacentP c i) (adjacentQ c i), hP]
  have hx : f (headXPrime c i) + f m * g (adjacentP c i) = 0 := by
    simpa only [g.map_add, g.map_mul, g.map_zero] using congrArg g hX
  have hPrefix : (f l2 * f l3) * J = g (adjacentP c i) := by
    rw [← hp, mul_assoc, a234DirectUnit2 c i, mul_one]
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(a234DirectEval c i).map_sub, (a234DirectEval c i).map_mul,
      a234DirectEval_X, a234DirectEval_X, a234DirectEval_C]
    change J * (g D * f l4) - f l4 = 0
    rw [← mul_assoc, mul_comm J (g D), a234DirectUnit2 c i, one_mul, sub_self]
  · apply RingHom.mem_ker.mpr
    rw [(a234DirectEval c i).map_sub, (a234DirectEval c i).map_mul,
      a234DirectEval_C, a234DirectEval_X, a234DirectEval_C]
    change f (headYPrime c i) - (g D * f l4) * f (fourthTail c i) = 0
    have ht : f (thirdTail c i) = f l4 * f (fourthTail c i) := by
      rw [adjacent34_tail_exact c i, f.map_mul]
    have htY : f (headYPrime c i) = g D * f (thirdTail c i) := by
      change g (adjacentScalar c i (headYPrime c i)) =
        g (adjacentQ c i * adjacentScalar c i l3) * g (adjacentScalar c i (thirdTail c i))
      rw [hY, adjacent23_tail_exact c i, (adjacentScalar c i).map_mul, ← mul_assoc,
        g.map_mul (adjacentQ c i * adjacentScalar c i l3) (adjacentScalar c i (thirdTail c i))]
    rw [htY, ht, mul_assoc, sub_self]
  · apply RingHom.mem_ker.mpr
    rw [(a234DirectEval c i).map_add, (a234DirectEval c i).map_mul,
      a234DirectEval_C, a234DirectEval_C, a234DirectEval_X]
    change f (headXPrime c i) + f ((m * l2) * l3) * J = 0
    rw [f.map_mul (m * l2) l3, f.map_mul m l2]
    calc
      _ = f (headXPrime c i) + f m * ((f l2 * f l3) * J) := by simp only [mul_assoc]
      _ = 0 := (congrArg (fun z : A234DirectFrom2 c i => f (headXPrime c i) + f m * z)
        hPrefix).trans hx

def a234DirectQuot : FourthPivot c i →+* A234DirectFrom2 c i :=
  Ideal.Quotient.lift (fourthPivotIdeal c i) (a234DirectEval c i)
    (fun _ hz => RingHom.mem_ker.mp (a234DirectEval_kills c i hz))

theorem a234DirectQuot_C (a : VChart c i) :
    a234DirectQuot c i (fourthPivotScalar c i a) = a234DirectC2 c i a := by
  simpa only [a234DirectQuot, fourthPivotScalar, fourthPivotMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using a234DirectEval_C c i a

theorem a234DirectQuot_P : a234DirectQuot c i (fourthPivotP c i) = a234DirectI2 c i := by
  simpa only [a234DirectQuot, fourthPivotP, fourthPivotMk, Ideal.Quotient.lift_mk,
    a234DirectVar] using a234DirectEval_X c i false

theorem a234DirectQuot_Q : a234DirectQuot c i (fourthPivotQ c i) = a234DirectQ4Value c i := by
  simpa only [a234DirectQuot, fourthPivotQ, fourthPivotMk, Ideal.Quotient.lift_mk,
    a234DirectVar] using a234DirectEval_X c i true

private theorem a234DirectDen4Unit : IsUnit (a234DirectQuot c i (a234DirectDen4 c i)) := by
  refine isUnit_of_mul_eq_one _ (a234DirectOpen2 c i (adjacentQ c i)) ?_
  change a234DirectQuot c i (fourthPivotP c i * fourthPivotScalar c i (headFactor c i 2)) *
    a234DirectOpen2 c i (adjacentQ c i) = 1
  rw [(a234DirectQuot c i).map_mul, a234DirectQuot_P, a234DirectQuot_C]
  calc
    _ = a234DirectOpen2 c i (a234DirectDen2 c i) * a234DirectI2 c i := by
      change (a234DirectI2 c i * a234DirectOpen2 c i (adjacentScalar c i (headFactor c i 2))) *
        a234DirectOpen2 c i (adjacentQ c i) =
        a234DirectOpen2 c i (adjacentQ c i * adjacentScalar c i (headFactor c i 2)) * a234DirectI2 c i
      rw [(a234DirectOpen2 c i).map_mul]
      ac_rfl
    _ = 1 := a234DirectUnit2 c i

def a234DirectHom : A234DirectFrom4 c i →+* A234DirectFrom2 c i :=
  IsLocalization.Away.lift (S := A234DirectFrom4 c i) (g := a234DirectQuot c i)
    (a234DirectDen4 c i) (a234DirectDen4Unit c i)

theorem actual_a234_direct_reads (a : FourthPivot c i) :
    a234DirectHom c i (a234DirectOpen4 c i a) = a234DirectQuot c i a :=
  IsLocalization.Away.lift_eq (S := A234DirectFrom4 c i) (g := a234DirectQuot c i)
    (a234DirectDen4 c i) (a234DirectDen4Unit c i) a

#print axioms a234DirectQuot
#print axioms a234DirectQuot_C
#print axioms a234DirectQuot_P
#print axioms a234DirectQuot_Q
#print axioms a234DirectHom
#print axioms actual_a234_direct_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
