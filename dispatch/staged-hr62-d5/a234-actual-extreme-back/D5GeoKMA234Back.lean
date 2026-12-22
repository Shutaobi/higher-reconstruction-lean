import D5GeoKMA234Direct

/-! The other extreme ring map on the actual central A234 triple. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

local instance a234BackSecondRing : CommRing (Adjacent c i) :=
  Ideal.Quotient.commRing (adjacentIdeal c i)
local instance a234BackSecondModule : Module (Adjacent c i) (Adjacent c i) :=
  @Semiring.toModule (Adjacent c i) (Ideal.Quotient.semiring (adjacentIdeal c i))
local instance a234BackSecondAction : DistribMulAction (Adjacent c i) (Adjacent c i) :=
  (a234BackSecondModule c i).toDistribMulAction
local instance a234BackFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a234BackFourthModule : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a234BackFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a234BackFourthModule c i).toDistribMulAction

def a234BackC4 : VChart c i →+* A234DirectFrom4 c i :=
  (a234DirectOpen4 c i).comp (fourthPivotScalar c i)
def a234BackI4 : A234DirectFrom4 c i :=
  IsLocalization.Away.invSelf (S := A234DirectFrom4 c i) (a234DirectDen4 c i)

theorem a234BackUnit4 :
    a234DirectOpen4 c i (a234DirectDen4 c i) * a234BackI4 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A234DirectFrom4 c i) (a234DirectDen4 c i)

def a234BackP2Value : A234DirectFrom4 c i :=
  a234DirectOpen4 c i (a234DirectDen4 c i) * a234BackC4 c i (headFactor c i 1)

private def a234BackVar : Bool → A234DirectFrom4 c i
  | false => a234BackP2Value c i
  | true => a234BackI4 c i

private def a234BackEval : MvPolynomial Bool (VChart c i) →+* A234DirectFrom4 c i :=
  MvPolynomial.eval₂Hom (a234BackC4 c i) (a234BackVar c i)

private theorem a234BackEval_C (a : VChart c i) :
    a234BackEval c i (MvPolynomial.C a) = a234BackC4 c i a := by
  simp only [a234BackEval, MvPolynomial.eval₂Hom_C]

private theorem a234BackEval_X (j : Bool) :
    a234BackEval c i (MvPolynomial.X j) = a234BackVar c i j := by
  simp only [a234BackEval, MvPolynomial.eval₂Hom_X']

private theorem a234BackEval_kills : adjacentIdeal c i ≤ RingHom.ker (a234BackEval c i) := by
  let l2 := headFactor c i 1
  let l3 := headFactor c i 2
  let l4 := headFactor c i 3
  let m := 2 * headFactor c i 0
  let g := a234DirectOpen4 c i
  let f := a234BackC4 c i
  let D := a234DirectDen4 c i
  let J := a234BackI4 c i
  have hP : fourthPivotP c i * fourthPivotQ c i = fourthPivotScalar c i l4 := by
    apply sub_eq_zero.mp
    change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
      fourthPivotMk c i (MvPolynomial.C l4) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [l4]))
  have hY : fourthPivotScalar c i (headYPrime c i) =
      fourthPivotQ c i * fourthPivotScalar c i (fourthTail c i) := by
    apply sub_eq_zero.mp
    change fourthPivotMk c i (MvPolynomial.C (headYPrime c i)) -
      fourthPivotMk c i (MvPolynomial.X true) * fourthPivotMk c i (MvPolynomial.C (fourthTail c i)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hX : fourthPivotScalar c i (headXPrime c i) +
      fourthPivotScalar c i ((m * l2) * l3) * fourthPivotP c i = 0 := by
    change fourthPivotMk c i (MvPolynomial.C (headXPrime c i)) +
      fourthPivotMk c i (MvPolynomial.C ((m * l2) * l3)) * fourthPivotMk c i (MvPolynomial.X false) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [m, l2, l3]))
  have hDen : g D = g (fourthPivotP c i) * f l3 :=
    g.map_mul (fourthPivotP c i) (fourthPivotScalar c i l3)
  have hq : g D * g (fourthPivotQ c i) = f l3 * f l4 := by
    rw [hDen]
    calc
      _ = f l3 * (g (fourthPivotP c i) * g (fourthPivotQ c i)) := by ac_rfl
      _ = _ := by
        rw [← g.map_mul (fourthPivotP c i) (fourthPivotQ c i), hP] <;> rfl
  have hMid : J * (f l3 * f l4) = g (fourthPivotQ c i) := by
    rw [← hq, ← mul_assoc, mul_comm J (g D), a234BackUnit4 c i, one_mul]
  have hy : f (headYPrime c i) = g (fourthPivotQ c i) * f (fourthTail c i) := by
    simpa only [g.map_mul] using congrArg g hY
  have hx : f (headXPrime c i) + f ((m * l2) * l3) * g (fourthPivotP c i) = 0 := by
    simpa only [g.map_add, g.map_mul, g.map_zero] using congrArg g hX
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(a234BackEval c i).map_sub, (a234BackEval c i).map_mul,
      a234BackEval_X, a234BackEval_X, a234BackEval_C]
    change (g D * f l2) * J - f l2 = 0
    rw [mul_assoc, mul_comm (f l2) J, ← mul_assoc, a234BackUnit4 c i, one_mul, sub_self]
  · apply RingHom.mem_ker.mpr
    rw [(a234BackEval c i).map_sub, (a234BackEval c i).map_mul,
      a234BackEval_C, a234BackEval_X, a234BackEval_C]
    change f (headYPrime c i) - J * f (nextTail c i) = 0
    rw [hy, adjacent23_tail_exact c i, adjacent34_tail_exact c i, f.map_mul, f.map_mul]
    calc
      _ = g (fourthPivotQ c i) * f (fourthTail c i) -
          (J * (f l3 * f l4)) * f (fourthTail c i) := by simp only [mul_assoc]
      _ = 0 := by rw [hMid, sub_self]
  · apply RingHom.mem_ker.mpr
    rw [(a234BackEval c i).map_add, (a234BackEval c i).map_mul,
      a234BackEval_C, a234BackEval_C, a234BackEval_X]
    change f (headXPrime c i) + f m * (g D * f l2) = 0
    have heq : f m * (g D * f l2) = f ((m * l2) * l3) * g (fourthPivotP c i) := by
      rw [hDen, f.map_mul (m * l2) l3, f.map_mul m l2]
      ac_rfl
    exact (congrArg (fun w => f (headXPrime c i) + w) heq).trans hx

def a234BackQuot : Adjacent c i →+* A234DirectFrom4 c i :=
  Ideal.Quotient.lift (adjacentIdeal c i) (a234BackEval c i)
    (fun _ hz => RingHom.mem_ker.mp (a234BackEval_kills c i hz))

theorem a234BackQuot_C (a : VChart c i) :
    a234BackQuot c i (adjacentScalar c i a) = a234BackC4 c i a := by
  simpa only [a234BackQuot, adjacentScalar, adjacentMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using a234BackEval_C c i a

theorem a234BackQuot_P : a234BackQuot c i (adjacentP c i) = a234BackP2Value c i := by
  simpa only [a234BackQuot, adjacentP, adjacentMk, Ideal.Quotient.lift_mk,
    a234BackVar] using a234BackEval_X c i false

theorem a234BackQuot_Q : a234BackQuot c i (adjacentQ c i) = a234BackI4 c i := by
  simpa only [a234BackQuot, adjacentQ, adjacentMk, Ideal.Quotient.lift_mk,
    a234BackVar] using a234BackEval_X c i true

private theorem a234BackDen2Unit : IsUnit (a234BackQuot c i (a234DirectDen2 c i)) := by
  refine isUnit_of_mul_eq_one _ (a234DirectOpen4 c i (fourthPivotP c i)) ?_
  change a234BackQuot c i (adjacentQ c i * adjacentScalar c i (headFactor c i 2)) *
    a234DirectOpen4 c i (fourthPivotP c i) = 1
  rw [(a234BackQuot c i).map_mul, a234BackQuot_Q, a234BackQuot_C]
  calc
    _ = a234DirectOpen4 c i (a234DirectDen4 c i) * a234BackI4 c i := by
      change (a234BackI4 c i * a234DirectOpen4 c i (fourthPivotScalar c i (headFactor c i 2))) *
        a234DirectOpen4 c i (fourthPivotP c i) =
        a234DirectOpen4 c i (fourthPivotP c i * fourthPivotScalar c i (headFactor c i 2)) * a234BackI4 c i
      rw [(a234DirectOpen4 c i).map_mul]
      ac_rfl
    _ = 1 := a234BackUnit4 c i

def a234BackHom : A234DirectFrom2 c i →+* A234DirectFrom4 c i :=
  IsLocalization.Away.lift (S := A234DirectFrom2 c i) (g := a234BackQuot c i)
    (a234DirectDen2 c i) (a234BackDen2Unit c i)

theorem actual_a234_back_reads (a : Adjacent c i) :
    a234BackHom c i (a234DirectOpen2 c i a) = a234BackQuot c i a :=
  IsLocalization.Away.lift_eq (S := A234DirectFrom2 c i) (g := a234BackQuot c i)
    (a234DirectDen2 c i) (a234BackDen2Unit c i) a

#print axioms a234BackQuot
#print axioms a234BackQuot_C
#print axioms a234BackQuot_P
#print axioms a234BackQuot_Q
#print axioms a234BackHom
#print axioms actual_a234_back_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
