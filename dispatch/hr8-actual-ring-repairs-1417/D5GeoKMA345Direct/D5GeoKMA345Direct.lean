import D5GeoKMAdjacent34ResidualOverlap
import D5GeoKMLastPivotRelators

/-! Literal extreme A₅→A₃ ring map on the 345 triple, not defined via A₄. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

-- Use the existing canonical quotient structures and semiring self-actions.
-- Ore-localized addition otherwise searches for these through the deep quotient.
local instance a345DThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance a345DThirdSelfModule : Module (ThirdPivot c i) (ThirdPivot c i) :=
  @Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))
local instance a345DThirdSelfAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (a345DThirdSelfModule c i).toDistribMulAction

abbrev a345DirectDen3 : ThirdPivot c i :=
  thirdPivotQ c i * thirdPivotScalar c i (headFactor c i 3)

def a345DirectScalar5 : VChart c i →+* FifthPivot c i :=
  (Ideal.Quotient.mk (fifthPivotIdeal c i)).comp Polynomial.C

abbrev a345DirectDen5 : FifthPivot c i :=
  fifthPivotP c i * a345DirectScalar5 c i (headFactor c i 3)

abbrev A345DirectFrom3 := Localization.Away (a345DirectDen3 c i)
abbrev A345DirectFrom5 := Localization.Away (a345DirectDen5 c i)

def a345DirectOpen3 : ThirdPivot c i →+* A345DirectFrom3 c i := algebraMap _ _
def a345DirectOpen5 : FifthPivot c i →+* A345DirectFrom5 c i := algebraMap _ _

def a345DirectC3 : VChart c i →+* A345DirectFrom3 c i :=
  (a345DirectOpen3 c i).comp (thirdPivotScalar c i)

def a345DirectI3 : A345DirectFrom3 c i :=
  IsLocalization.Away.invSelf (S := A345DirectFrom3 c i) (a345DirectDen3 c i)

private theorem a345DirectUnit3 :
    a345DirectOpen3 c i (a345DirectDen3 c i) * a345DirectI3 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := A345DirectFrom3 c i) (a345DirectDen3 c i)

private def a345DirectEval : Polynomial (VChart c i) →+* A345DirectFrom3 c i :=
  Polynomial.eval₂RingHom (a345DirectC3 c i) (a345DirectI3 c i)

private theorem a345DirectEval_C (a : VChart c i) :
    a345DirectEval c i (Polynomial.C a) = a345DirectC3 c i a := by
  simp only [a345DirectEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem a345DirectEval_X : a345DirectEval c i Polynomial.X = a345DirectI3 c i := by
  simp only [a345DirectEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem a345DirectEval_kills : fifthPivotIdeal c i ≤ RingHom.ker (a345DirectEval c i) := by
  let l3 := headFactor c i 2
  let l4 := headFactor c i 3
  let l5 := headFactor c i 4
  let m := (2 * headFactor c i 0) * headFactor c i 1
  let g := a345DirectOpen3 c i
  let f := a345DirectC3 c i
  let D := a345DirectDen3 c i
  let J := a345DirectI3 c i
  have hP : thirdPivotP c i * thirdPivotQ c i = thirdPivotScalar c i l3 := by
    apply sub_eq_zero.mp
    change thirdPivotMk c i (MvPolynomial.X false) * thirdPivotMk c i (MvPolynomial.X true) -
      thirdPivotMk c i (MvPolynomial.C l3) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [l3]))
  have hY : thirdPivotScalar c i (headYPrime c i) =
      thirdPivotQ c i * thirdPivotScalar c i (thirdTail c i) := by
    apply sub_eq_zero.mp
    change thirdPivotMk c i (MvPolynomial.C (headYPrime c i)) -
      thirdPivotMk c i (MvPolynomial.X true) * thirdPivotMk c i (MvPolynomial.C (thirdTail c i)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hX : thirdPivotScalar c i (headXPrime c i) +
      thirdPivotScalar c i m * thirdPivotP c i = 0 := by
    change thirdPivotMk c i (MvPolynomial.C (headXPrime c i)) +
      thirdPivotMk c i (MvPolynomial.C m) * thirdPivotMk c i (MvPolynomial.X false) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [m]))
  have hp : g (thirdPivotP c i) * g D = f l3 * f l4 := by
    change g (thirdPivotP c i) * g (thirdPivotQ c i * thirdPivotScalar c i l4) =
      g (thirdPivotScalar c i l3) * g (thirdPivotScalar c i l4)
    rw [g.map_mul (thirdPivotQ c i) (thirdPivotScalar c i l4), ← mul_assoc,
      ← g.map_mul (thirdPivotP c i) (thirdPivotQ c i), hP]
  have hy : f (headYPrime c i) = g D * f l5 := by
    change g (thirdPivotScalar c i (headYPrime c i)) =
      g (thirdPivotQ c i * thirdPivotScalar c i l4) * g (thirdPivotScalar c i l5)
    rw [hY, adjacent34_tail_exact c i, fourthTail, (thirdPivotScalar c i).map_mul,
      ← mul_assoc, g.map_mul (thirdPivotQ c i * thirdPivotScalar c i l4) (thirdPivotScalar c i l5)]
  have hx : f (headXPrime c i) + f m * g (thirdPivotP c i) = 0 := by
    simpa only [g.map_add, g.map_mul, g.map_zero] using congrArg g hX
  have H := lastPivot_reverse_relators (f (headXPrime c i)) (f (headYPrime c i))
    (f m) (f l3 * f l4) (f l5) (g (thirdPivotP c i)) (g D) J
    (a345DirectUnit3 c i) hp hy hx
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [(a345DirectEval c i).map_sub, (a345DirectEval c i).map_mul,
      a345DirectEval_C, a345DirectEval_X]
    exact sub_eq_zero.mpr H.1
  · apply RingHom.mem_ker.mpr
    simp only [(a345DirectEval c i).map_add, (a345DirectEval c i).map_mul,
      a345DirectEval_C, a345DirectEval_X]
    change f (headXPrime c i) + f ((m * l3) * l4) * J = 0
    rw [f.map_mul (m * l3) l4, f.map_mul m l3]
    simpa only [mul_assoc] using H.2

def a345DirectQuot : FifthPivot c i →+* A345DirectFrom3 c i :=
  Ideal.Quotient.lift (fifthPivotIdeal c i) (a345DirectEval c i)
    (fun _ h => RingHom.mem_ker.mp (a345DirectEval_kills c i h))

private theorem a345DirectQuot_C (a : VChart c i) :
    a345DirectQuot c i (a345DirectScalar5 c i a) = a345DirectC3 c i a := by
  simpa only [a345DirectQuot, a345DirectScalar5, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using a345DirectEval_C c i a

private theorem a345DirectQuot_P :
    a345DirectQuot c i (fifthPivotP c i) = a345DirectI3 c i := by
  simpa only [a345DirectQuot, fifthPivotP, Ideal.Quotient.lift_mk] using a345DirectEval_X c i

private theorem a345DirectDen5Unit : IsUnit (a345DirectQuot c i (a345DirectDen5 c i)) := by
  refine isUnit_of_mul_eq_one _ (a345DirectOpen3 c i (thirdPivotQ c i)) ?_
  rw [a345DirectDen5, (a345DirectQuot c i).map_mul, a345DirectQuot_P, a345DirectQuot_C]
  calc
    _ = a345DirectOpen3 c i (a345DirectDen3 c i) * a345DirectI3 c i := by
      change
        (a345DirectI3 c i * a345DirectOpen3 c i
          (thirdPivotScalar c i (headFactor c i 3))) * a345DirectOpen3 c i (thirdPivotQ c i) =
        a345DirectOpen3 c i
          (thirdPivotQ c i * thirdPivotScalar c i (headFactor c i 3)) * a345DirectI3 c i
      rw [(a345DirectOpen3 c i).map_mul]
      ac_rfl
    _ = 1 := a345DirectUnit3 c i

def a345DirectHom : A345DirectFrom5 c i →+* A345DirectFrom3 c i :=
  IsLocalization.Away.lift (S := A345DirectFrom5 c i) (g := a345DirectQuot c i)
    (a345DirectDen5 c i) (a345DirectDen5Unit c i)

theorem actual_a345_direct_reads :
    (∀ a : VChart c i, a345DirectHom c i (a345DirectOpen5 c i
      (a345DirectScalar5 c i a)) = a345DirectC3 c i a) ∧
    a345DirectHom c i (a345DirectOpen5 c i (fifthPivotP c i)) = a345DirectI3 c i := by
  constructor
  · intro a
    exact (IsLocalization.Away.lift_eq (S := A345DirectFrom5 c i) (g := a345DirectQuot c i)
      (a345DirectDen5 c i) (a345DirectDen5Unit c i) (a345DirectScalar5 c i a)).trans
      (a345DirectQuot_C c i a)
  · exact (IsLocalization.Away.lift_eq (S := A345DirectFrom5 c i) (g := a345DirectQuot c i)
      (a345DirectDen5 c i) (a345DirectDen5Unit c i) (fifthPivotP c i)).trans
      (a345DirectQuot_P c i)

/-- Any independently constructed A₅→A₄→A₃ path agrees with the direct map
as soon as its genuine old coordinates have these readings. -/
theorem actual_a345_direct_unique (through : A345DirectFrom5 c i →+* A345DirectFrom3 c i)
    (hC : ∀ a : VChart c i, through (a345DirectOpen5 c i
      (a345DirectScalar5 c i a)) = a345DirectC3 c i a)
    (hP : through (a345DirectOpen5 c i (fifthPivotP c i)) = a345DirectI3 c i) :
    through = a345DirectHom c i := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a345DirectDen5 c i))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change through (a345DirectOpen5 c i (a345DirectScalar5 c i a)) =
      a345DirectHom c i (a345DirectOpen5 c i (a345DirectScalar5 c i a))
    exact (hC a).trans (((actual_a345_direct_reads c i).1 a).symm)
  · change through (a345DirectOpen5 c i (fifthPivotP c i)) =
      a345DirectHom c i (a345DirectOpen5 c i (fifthPivotP c i))
    exact hP.trans (actual_a345_direct_reads c i).2.symm

#print axioms a345DirectQuot
#print axioms a345DirectHom
#print axioms actual_a345_direct_reads
#print axioms actual_a345_direct_unique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
