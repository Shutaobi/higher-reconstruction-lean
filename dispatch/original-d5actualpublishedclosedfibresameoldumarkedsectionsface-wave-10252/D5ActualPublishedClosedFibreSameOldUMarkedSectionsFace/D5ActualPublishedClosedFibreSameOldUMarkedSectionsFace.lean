import D5ActualPublishedClosedFibreSameOldUMarkedSections
import D5ActualPublishedClosedFibreSameOldUFaceScalar

/-! On the actual old-window restrictions the original j,p are read
at their two endpoints. The structure-module restriction is the
literal old ring arrow, not a separate module comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)

theorem nativeD5OriginalKappaOldUMarkedSectionsUnit_face
    (a : NativeD5OriginalKappaOldWindowRing K I) :
    nativeD5OriginalKappaOldWindowModuleRestrict K h U
        (nativeD5OriginalKappaOldUMarkedSectionsUnit D I a) =
      nativeD5OriginalKappaOldUMarkedSectionsUnit D J
        (nativeD5OriginalKappaOldWindowRingRestrict K h a) :=
  (PresheafOfModules.naturality_apply D.unit.val
    (homOfLE (actualOldKappaFiniteWindow_le K h)).op a).symm

theorem nativeD5OriginalKappaOldUMarkedSectionsProjection_face
    (x : NativeD5OriginalKappaOldWindowUSections K U I) :
    nativeD5OriginalKappaOldWindowRingRestrict K h
        (nativeD5OriginalKappaOldUMarkedSectionsProjection D I x) =
      nativeD5OriginalKappaOldUMarkedSectionsProjection D J
        (nativeD5OriginalKappaOldWindowModuleRestrict K h U x) :=
  (PresheafOfModules.naturality_apply D.projection.val
    (homOfLE (actualOldKappaFiniteWindow_le K h)).op x).symm

#print axioms nativeD5OriginalKappaOldUMarkedSectionsUnit_face
#print axioms nativeD5OriginalKappaOldUMarkedSectionsProjection_face
end HigherReconstruction.D5ActualAffine
end
