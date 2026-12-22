import D5NativeKMSixthChartDenominatorCover
import D5GeoKMResidualHeadEvalOnly

/-! The actual old A4 factors on the overlap of the two first D5 charts:
clearing the named reciprocal coordinate V reads back H and the original
factors 1+b_j V. These are exact homogeneous-pair identities, not merely
equalities after changing the Cartan marking. No Proj image is asserted. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

/-- Use the literal quotient ring/self-action directly on both original
reciprocal first charts, instead of typeclass search through Ore
localization and the completed coordinate expressions. -/
local instance ratioClearingChartRing {R : Type u} [CommRing R] (d : Side R) :
    CommRing (Chart d) := Ideal.Quotient.commRing (relations d)
local instance ratioClearingChartModule {R : Type u} [CommRing R] (d : Side R) :
    Module (Chart d) (Chart d) := @Semiring.toModule (Chart d) (Ideal.Quotient.semiring (relations d))
local instance ratioClearingChartAction {R : Type u} [CommRing R] (d : Side R) :
    DistribMulAction (Chart d) (Chart d) := (ratioClearingChartModule d).toDistribMulAction

def nativeUChartFactor (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 5) :
    nativeUChartRing c i :=
  1 + (chartCoeff c (actual c i).rev) (frameArcCoeff c j) * nativeUChartRatio c i

theorem nativeUChart_headFactor_reciprocal_clearing
    (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 5) :
    actualOverlap c i (algebraMap (VChart c i) (Overlap (actual c i)) (headFactor c i j)) *
        gen (actual c i).rev =
      algebraMap (nativeUChartRing c i) (Overlap (actual c i).rev) (nativeUChartFactor c i j) := by
  rw [nativeUChartFactor, map_add, map_one, map_mul]
  change actualOverlap c i (gen (actual c i) + coeff (actual c i) (frameArcCoeff c j)) *
      gen (actual c i).rev =
    1 + coeff (actual c i).rev (frameArcCoeff c j) * gen (actual c i).rev
  rw [map_add, actualOverlap_gen, actualOverlap_coeff, add_mul, recip_gen]

theorem nativeUChart_headYPrime_reciprocal_clearing
    (c : K) (i : {z : K // z ^ 2 = -1}) :
    actualOverlap c i (algebraMap (VChart c i) (Overlap (actual c i)) (headYPrime c i)) *
        gen (actual c i).rev ^ 2 =
      algebraMap (nativeUChartRing c i) (Overlap (actual c i).rev) (nativeUChartH c i) := by
  let z0 : Local.BaseRing c := -Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.y)
  rw [nativeUChartH, map_add, map_one, map_mul, map_pow]
  change actualOverlap c i (coeff (actual c i) z0 + gen (actual c i) ^ 2) *
      gen (actual c i).rev ^ 2 =
    1 + gen (actual c i).rev ^ 2 * coeff (actual c i).rev z0
  have u2 : recipGen (actual c i).rev ^ 2 * gen (actual c i).rev ^ 2 = 1 := by
    rw [← mul_pow, recip_gen, one_pow]
  rw [map_add, map_pow, actualOverlap_coeff, actualOverlap_gen, add_mul, u2]
  exact add_comm (coeff (actual c i).rev z0 * gen (actual c i).rev ^ 2) 1 |>.trans
    (congrArg (fun x : Overlap (actual c i).rev => 1 + x) (mul_comm _ _))

theorem nativeUChart_tail_reciprocal_clearing
    (c : K) (i : {z : K // z ^ 2 = -1}) (J : Finset (Fin 5)) :
    actualOverlap c i (algebraMap (VChart c i) (Overlap (actual c i))
      (∏ j ∈ J, headFactor c i j)) * gen (actual c i).rev ^ J.card =
    ∏ j ∈ J, algebraMap (nativeUChartRing c i) (Overlap (actual c i).rev) (nativeUChartFactor c i j) := by
  let f : VChart c i →+* Overlap (actual c i).rev :=
    (actualOverlap c i).toRingHom.comp (algebraMap (VChart c i) (Overlap (actual c i)))
  change f (∏ j ∈ J, headFactor c i j) * gen (actual c i).rev ^ J.card = _
  rw [map_prod]
  calc
    _ = (∏ j ∈ J, f (headFactor c i j)) * (∏ _j ∈ J, gen (actual c i).rev) := by
      rw [Finset.prod_const]
    _ = ∏ j ∈ J, f (headFactor c i j) * gen (actual c i).rev := by
      rw [Finset.prod_mul_distrib]
    _ = _ := Finset.prod_congr rfl (fun j _ => nativeUChart_headFactor_reciprocal_clearing c i j)

#print axioms nativeUChart_headFactor_reciprocal_clearing
#print axioms nativeUChart_headYPrime_reciprocal_clearing
#print axioms nativeUChart_tail_reciprocal_clearing

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
