import D5GeoKMW4UniversalRatioGeneration

/-!
A negative control at the actual W4 special fiber: the displayed positive
and inter-factor rows of K–M §4 do not alone generate the graph ideal in
this affine open. K–M defines the graph *closure*; this is not an objection
to that construction. It is an explicit guard against replacing that
closure with just the displayed rows and silently cancelling q₄ℓ₅.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [Field K]

private def originCartan : Cartan K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun _ => 0)

private theorem origin_ell (j : Fin 5) : originCartan K (ell K j) = 0 := by
  simp only [originCartan, ell, map_add, MvPolynomial.eval₂Hom_X', add_zero]

private theorem origin_head : originCartan K (headProduct K) = 0 := by
  simp only [headProduct, map_mul, origin_ell, mul_zero]

private def displayedTestVar : OldVar → K
  | .xPrime => 1
  | .yPrime => 0
  | .xi1 => 0
  | .xi2 => 0
  | .xi3 => 0
  | .eta4 => 0

private def displayedTestRaw : BPoly K →+* K :=
  MvPolynomial.eval₂Hom (originCartan K) (displayedTestVar K)

private theorem displayedTestRaw_C (a : Cartan K) :
    displayedTestRaw K (MvPolynomial.C a) = originCartan K a := by
  simp only [displayedTestRaw, MvPolynomial.eval₂Hom_C]
private theorem displayedTestRaw_X (j : OldVar) :
    displayedTestRaw K (MvPolynomial.X j) = displayedTestVar K j := by
  simp only [displayedTestRaw, MvPolynomial.eval₂Hom_X']

private theorem displayedTestRaw_relation : displayedTestRaw K (ambientRel K) = 0 := by
  simp only [ambientRel, map_add, map_mul, displayedTestRaw_C, displayedTestRaw_X,
    displayedTestVar, vProduct, origin_head, origin_ell, mul_zero, add_zero]

/-- x′=1 on the origin of the old Cartan parameters; the other five coordinates vanish. -/
def w4DisplayedRowsTestPoint : B4 K →+* K :=
  Ideal.Quotient.lift (ambientIdeal K) (displayedTestRaw K) (fun z hz => by
    have h : ambientIdeal K ≤ RingHom.ker (displayedTestRaw K) := by
      apply Ideal.span_le.mpr
      intro w hw
      have he : w = ambientRel K := Set.mem_singleton_iff.mp hw
      subst w
      exact RingHom.mem_ker.mpr (displayedTestRaw_relation K)
    exact RingHom.mem_ker.mp (h hz))

private theorem test_C (a : Cartan K) :
    w4DisplayedRowsTestPoint K (bCoeff K a) = originCartan K a :=
  displayedTestRaw_C K a
private theorem test_X (j : OldVar) :
    w4DisplayedRowsTestPoint K (bVar K j) = displayedTestVar K j :=
  displayedTestRaw_X K j

private abbrev x1 : B4 K := bVar K .xi1
private abbrev x2 : B4 K := bVar K .xi2
private abbrev x3 : B4 K := bVar K .xi3
private abbrev q : B4 K := bVar K .eta4
private abbrev y : B4 K := bVar K .yPrime
private abbrev l (j : Fin 5) : B4 K := bCoeff K (ell K j)

/-- The literal written positive and pair rows, after v=u₁=u₂=u₃=v₄=1. -/
def w4DisplayedPositiveRows : Set (B4 K) :=
  {y K * x1 K - l K 1 * l K 2 * l K 3 * l K 4,
   y K * x2 K - l K 2 * l K 3 * l K 4,
   y K * x3 K - l K 3 * l K 4,
   y K - q K * l K 4,
   x1 K - x2 K * l K 1,
   x1 K - x3 K * l K 1 * l K 2,
   x2 K - x3 K * l K 2,
   x1 K * q K - l K 1 * l K 2 * l K 3,
   x2 K * q K - l K 2 * l K 3,
   x3 K * q K - l K 3}

theorem w4DisplayedPositiveRows_at_test :
    Ideal.span (w4DisplayedPositiveRows K) ≤ RingHom.ker (w4DisplayedRowsTestPoint K) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [w4DisplayedPositiveRows, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply RingHom.mem_ker.mpr <;>
    simp only [map_sub, map_mul, test_X, test_C, displayedTestVar, origin_ell, mul_zero, sub_self]

/-- This negative row is part of the actual graph kernel, without making q₄ℓ₅ invertible. -/
def w4MissingXRel : B4 K :=
  bVar K .xPrime + 2 * bCoeff K (headProduct K) * bVar K .xi3

theorem w4MissingXRel_exact_kernel : w4MissingXRel K ∈ RingHom.ker (ambientToE4 K) := by
  apply RingHom.mem_ker.mpr
  simp only [w4MissingXRel, map_add, map_mul, map_ofNat, universal_w4_read_ratio, universal_w4_read_coeff,
    ratioValue, neg_add_cancel]

theorem w4MissingXRel_not_of_displayed :
    w4MissingXRel K ∉ Ideal.span (w4DisplayedPositiveRows K) := by
  intro h
  have h0 : w4DisplayedRowsTestPoint K (w4MissingXRel K) = 0 :=
    RingHom.mem_ker.mp (w4DisplayedPositiveRows_at_test K h)
  have h1 : w4DisplayedRowsTestPoint K (w4MissingXRel K) = 1 := by
    simp only [w4MissingXRel, map_add, map_mul, test_X, test_C, displayedTestVar, origin_head,
      mul_zero, add_zero]
  exact one_ne_zero (h1.symm.trans h0)

#print axioms w4DisplayedPositiveRows_at_test
#print axioms w4MissingXRel_exact_kernel
#print axioms w4MissingXRel_not_of_displayed

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
