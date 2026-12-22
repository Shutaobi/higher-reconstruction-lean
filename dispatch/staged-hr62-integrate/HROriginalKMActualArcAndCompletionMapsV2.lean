import HigherReconstruction.D5GeoMarked
import Mathlib.AlgebraicGeometry.Scheme

/-!
The two bases in the manuscript are genuinely different. The marked
arc has domain Spec K[[t]] and target the five-dimensional Cartan base.
The second base-change arrow is from the completed local contraction
ring to the already existing affine contraction target over that
arc. Both arrows are the exact earlier ring maps. This file does not
postulate or claim the chart fiber products.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMActualArcAndCompletionMaps

open GenericDoubleRoot Weyl Singular
universe u
variable {K : Type u} [Field K]

def originalArcSpec (c : K) : Spec (.of (Base K)) ⟶ Spec (.of (Cartan K)) :=
  Spec.map (CommRingCat.ofHom (parameter c))

theorem originalArcSpec_true_mark (c : K) (j : Fin 5) :
    parameter c (MvPolynomial.X j) = diskArc c j := parameter_X c j

theorem originalArcSpec_true_constant (c a : K) : parameter c (MvPolynomial.C a) = PowerSeries.C a :=
  parameter_C c a

variable [CharZero K]

def originalCompletionSpec (c : K) :
    Spec (.of (Local.BaseRing c)) ⟶ Spec (.of (Surface c)) :=
  Spec.map (CommRingCat.ofHom (morphism c))

theorem originalCompletion_reads_affine_target (c : K) (a : Surface c) :
    stalkCompletion c (algebraMap _ _ (algebraMap (Surface c) (Stalk c) a)) = morphism c a :=
  stalkCompletion_apply c a

theorem originalCompletion_reads_true_coordinate (c : K) (j : V) :
    stalkCompletion c (algebraMap _ _ (algebraMap (Surface c) (Stalk c)
      (Ideal.Quotient.mk (equation c) (coord j)))) =
        Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X j) :=
  stalkCompletion_coord c j

#print axioms originalArcSpec
#print axioms originalArcSpec_true_mark
#print axioms originalCompletionSpec
#print axioms originalCompletion_reads_affine_target
#print axioms originalCompletion_reads_true_coordinate

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMActualArcAndCompletionMaps
