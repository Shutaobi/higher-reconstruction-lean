import HROriginalKMOriginalWireArcScalarSquare

/-!
Given the actual marked commutative ring square from the first wire
surface and formal disk, the inverse coordinate substitution gives
the unique candidate polynomial evaluation. Its relation vanishes
because we already proved the same actual original hypersurface
equation specializes to the affine contraction target relation.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcUniversalEval

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (l : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* A) (d : Base K →+* A)

def wireArcEvaluation (i : K) : Poly K →+* A :=
  MvPolynomial.eval₂Hom d (fun
    | Coord.x => -(d (PowerSeries.C i)) * l (wireXBar K)
    | Coord.y => -l (wireZBar K)
    | Coord.z => -l (wireYBar K))

theorem wireArcEvaluation_C (i : K) (a : Base K) :
    wireArcEvaluation l d i (MvPolynomial.C a) = d a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem wireArcEvaluation_x (i : K) :
    wireArcEvaluation l d i (MvPolynomial.X Coord.x) = -(d (PowerSeries.C i)) * l (wireXBar K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem wireArcEvaluation_y (i : K) :
    wireArcEvaluation l d i (MvPolynomial.X Coord.y) = -l (wireZBar K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem wireArcEvaluation_z (i : K) :
    wireArcEvaluation l d i (MvPolynomial.X Coord.z) = -l (wireYBar K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

variable (c : K)
variable (h : l.comp (originalBToSurface K) = d.comp (parameter c))

include h in
private theorem wireArcEvaluation_onCoeff (i : K) :
    (wireArcEvaluation l d i).comp (wireArcCoeff c) =
      (l.comp (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K))).comp
        (MvPolynomial.C : KMOverlap.UniversalSixth.HROriginalWireBase.Coeff K →+* KMOverlap.UniversalSixth.HROriginalWireBase.Raw K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have e := DFunLike.congr_fun h (MvPolynomial.C a : OriginalParameters K)
    change l (originalBToSurface K (MvPolynomial.C a)) = d (parameter c (MvPolynomial.C a)) at e
    rw [parameter_C] at e
    simp only [originalBToSurface, originalBToSurfaceRaw, RingHom.comp_apply] at e
    have hC : (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom
        (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.rename_C _ _
    rw [hC] at e
    change wireArcEvaluation l d i (wireArcCoeff c (MvPolynomial.C a)) =
      l (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (MvPolynomial.C (MvPolynomial.C a)))
    simp only [wireArcCoeff, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, wireArcEvaluation_C]
    exact e.symm
  · intro j
    cases j with
    | none =>
      change wireArcEvaluation l d i (wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.z K)) = l (wireZBar K)
      rw [wireArcCoeff_z, map_neg, wireArcEvaluation_y, neg_neg]
    | some j =>
      have e := DFunLike.congr_fun h (MvPolynomial.X j : OriginalParameters K)
      change l (originalBToSurface K (MvPolynomial.X j)) = d (parameter c (MvPolynomial.X j)) at e
      rw [parameter_X] at e
      simp only [originalBToSurface, originalBToSurfaceRaw, RingHom.comp_apply] at e
      have hX : (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom
          (MvPolynomial.X j : OriginalParameters K) = MvPolynomial.X (some j) := MvPolynomial.rename_X _ _
      rw [hX] at e
      change wireArcEvaluation l d i (wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.root K j)) =
        l (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)
          (MvPolynomial.C (MvPolynomial.X (some j))))
      rw [wireArcCoeff_root]
      change wireArcEvaluation l d i (MvPolynomial.C (diskArc c j)) = _
      rw [wireArcEvaluation_C]
      exact e.symm

include h in
theorem wireArcEvaluation_onWire (i : K) (hi : i ^ 2 = -1) :
    (wireArcEvaluation l d i).comp (wireArcRaw c i) =
      l.comp (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change wireArcEvaluation l d i (wireArcRaw c i (MvPolynomial.C a)) =
      l (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (MvPolynomial.C a))
    rw [wireArcRaw_C]
    exact DFunLike.congr_fun (wireArcEvaluation_onCoeff l d c h i) a
  · intro j
    cases j with
    | false =>
      change wireArcEvaluation l d i (wireArcRaw c i (KMOverlap.UniversalSixth.HROriginalWireBase.x K)) = l (wireXBar K)
      rw [wireArcRaw_X, map_mul, wireArcI, wireArcEvaluation_C, wireArcEvaluation_x]
      have hk : d (PowerSeries.C i) ^ 2 = -1 := by
        rw [← map_pow, ← map_pow, hi, map_neg, map_one, map_neg, map_one]
      rw [← mul_assoc, mul_neg, ← pow_two, hk, neg_neg, one_mul]
    | true =>
      change wireArcEvaluation l d i (wireArcRaw c i (KMOverlap.UniversalSixth.HROriginalWireBase.y K)) = l (wireYBar K)
      rw [wireArcRaw_Y, map_neg, wireArcEvaluation_z, neg_neg]

include h in
theorem wireArcEvaluation_kills_relation (i : K) (hi : i ^ 2 = -1) :
    wireArcEvaluation l d i (relation c) = 0 := by
  let Q := KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K
  let w := KMOverlap.UniversalSixth.HROriginalWireBase.equation K
  have e := DFunLike.congr_fun (wireArcEvaluation_onWire l d c h i hi) w
  change wireArcEvaluation l d i (wireArcRaw c i w) = l (Ideal.Quotient.mk Q w) at e
  have hz : Ideal.Quotient.mk Q w = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [wireArcRaw_equation c i hi, map_neg, hz, map_zero, neg_eq_zero] at e
  exact e

#print axioms wireArcEvaluation_C
#print axioms wireArcEvaluation_onWire
#print axioms wireArcEvaluation_kills_relation

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcUniversalEval
