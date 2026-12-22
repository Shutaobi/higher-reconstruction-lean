import HROriginalKMOriginalWireArcUniversalLift

/-!
The marked affine ring pushout is the manuscript's actual contraction
target, with its specified disk and original wire arrows. This is the
native CommRingCat universal property, to be transported by Spec only
after the relevant pinned library proof permits that step.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcRingPushout

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalLift KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]

abbrev wireArcL (K : Type u) [Field K] :=
  CommRingCat.ofHom (originalBToSurface K)

abbrev wireArcR (c : K) := CommRingCat.ofHom (parameter c)

theorem wireArcRing_square (c i : K) (hi : i ^ 2 = -1) :
    wireArcL K ≫ CommRingCat.ofHom (wireToAffineArc c i hi) =
      wireArcR c ≫ CommRingCat.ofHom (affineArcFromDisk c) := by
  apply CommRingCat.hom_ext
  exact wireToAffineArc_reads_parameter c i hi

def wireArcRingCocone (c i : K) (hi : i ^ 2 = -1) : PushoutCocone (wireArcL K) (wireArcR c) :=
  PushoutCocone.mk (CommRingCat.ofHom (wireToAffineArc c i hi)) (CommRingCat.ofHom (affineArcFromDisk c))
    (wireArcRing_square c i hi)

private theorem onWireArcCandidate (c : K) (s : PushoutCocone (wireArcL K) (wireArcR c)) :
    s.inl.hom.comp (originalBToSurface K) = s.inr.hom.comp (parameter c) :=
  congrArg (fun a => a.hom) s.condition

def wireArcRingCocone_isColimit (c i : K) (hi : i ^ 2 = -1) : IsColimit (wireArcRingCocone c i hi) := by
  refine PushoutCocone.IsColimit.mk (wireArcRing_square c i hi)
    (fun s => CommRingCat.ofHom (wireArcLift s.inl.hom s.inr.hom c (onWireArcCandidate c s) i hi)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    exact wireArcLift_onWire s.inl.hom s.inr.hom c (onWireArcCandidate c s) i hi
  · intro s
    apply CommRingCat.hom_ext
    exact wireArcLift_onDisk s.inl.hom s.inr.hom c (onWireArcCandidate c s) i hi
  · intro s m hl hr
    apply CommRingCat.hom_ext
    apply wireArcLift_unique c i hi
    · exact (congrArg (fun a => a.hom) hr).trans
        (wireArcLift_onDisk s.inl.hom s.inr.hom c (onWireArcCandidate c s) i hi).symm
    · exact (congrArg (fun a => a.hom) hl).trans
        (wireArcLift_onWire s.inl.hom s.inr.hom c (onWireArcCandidate c s) i hi).symm

theorem originalArc_affine_ring_pushout (c i : K) (hi : i ^ 2 = -1) :
    IsPushout (wireArcL K) (wireArcR c) (CommRingCat.ofHom (wireToAffineArc c i hi))
      (CommRingCat.ofHom (affineArcFromDisk c)) :=
  ⟨⟨wireArcRing_square c i hi⟩, ⟨wireArcRingCocone_isColimit c i hi⟩⟩

#print axioms wireArcRing_square
#print axioms wireArcRingCocone_isColimit
#print axioms originalArc_affine_ring_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcRingPushout
