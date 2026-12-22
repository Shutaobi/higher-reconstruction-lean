import HROriginalKMOriginalWireArcUniversalEval

/-!
The actual normalized affine contraction-target quotient has the
ring pushout universal property. This file gives the concrete lift,
its two readbacks, and uniqueness on the exact three coordinates,
separate from the categorical packaging and any Spec preservation.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcUniversalLift

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalEval KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (l : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* A) (d : Base K →+* A)
variable (c : K)
variable (h : l.comp (originalBToSurface K) = d.comp (parameter c))
variable (i : K) (hi : i ^ 2 = -1)

def wireArcLift : Surface c →+* A :=
  Ideal.Quotient.lift (equation c) (wireArcEvaluation l d i) (by
    have hker : equation c ≤ RingHom.ker (wireArcEvaluation l d i) := by
      apply Ideal.span_le.mpr
      intro a ha
      have he : a = relation c := Set.mem_singleton_iff.mp ha
      rw [he]
      exact RingHom.mem_ker.mpr (wireArcEvaluation_kills_relation l d c h i hi)
    exact fun _ ha => RingHom.mem_ker.mp (hker ha))

theorem wireArcLift_mk (a : Poly K) :
    wireArcLift l d c h i hi (Ideal.Quotient.mk (equation c) a) = wireArcEvaluation l d i a := by
  simp only [wireArcLift, Ideal.Quotient.lift_mk]

theorem wireArcLift_onDisk : (wireArcLift l d c h i hi).comp (affineArcFromDisk c) = d := by
  apply RingHom.ext
  intro a
  change wireArcLift l d c h i hi (Ideal.Quotient.mk (equation c) (MvPolynomial.C a)) = d a
  rw [wireArcLift_mk, wireArcEvaluation_C]

theorem wireArcLift_onWire : (wireArcLift l d c h i hi).comp (wireToAffineArc c i hi) = l := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change wireArcLift l d c h i hi
    (wireToAffineArc c i hi (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) a)) =
      l (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) a)
  rw [wireToAffineArc_mk, wireArcLift_mk]
  exact DFunLike.congr_fun (wireArcEvaluation_onWire l d c h i hi) a

theorem wireArcLift_unique (c i : K) (hi : i ^ 2 = -1) (F G : Surface c →+* A)
    (hd : F.comp (affineArcFromDisk c) = G.comp (affineArcFromDisk c))
    (hw : F.comp (wireToAffineArc c i hi) = G.comp (wireToAffineArc c i hi)) : F = G := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hd a
  · intro j
    change F (affineArcVar c j) = G (affineArcVar c j)
    cases j with
    | x =>
      have ht : F (affineArcFromDisk c (PowerSeries.C i)) = G (affineArcFromDisk c (PowerSeries.C i)) :=
        DFunLike.congr_fun hd (PowerSeries.C i)
      have hx : F (wireToAffineArc c i hi (wireXBar K)) = G (wireToAffineArc c i hi (wireXBar K)) :=
        DFunLike.congr_fun hw (wireXBar K)
      rw [affineArcVar_x_read c i hi, map_mul, map_mul, map_neg, map_neg, ht, hx]
    | y =>
      have hy : F (wireToAffineArc c i hi (wireZBar K)) = G (wireToAffineArc c i hi (wireZBar K)) :=
        DFunLike.congr_fun hw (wireZBar K)
      rw [affineArcVar_y_read c i hi, map_neg, map_neg, hy]
    | z =>
      have hz : F (wireToAffineArc c i hi (wireYBar K)) = G (wireToAffineArc c i hi (wireYBar K)) :=
        DFunLike.congr_fun hw (wireYBar K)
      rw [affineArcVar_z_read c i hi, map_neg, map_neg, hz]

#print axioms wireArcLift_onDisk
#print axioms wireArcLift_onWire
#print axioms wireArcLift_unique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcUniversalLift
