import HROriginalKMOldGenericBRead
import D5ActualAwayRingPushout
import HROriginalKMNativeSpecPushout

/-! Over the literal original D(B) chart, invert the image of the
actual X′ from the old V chart. The two maps to the first scheme
agree by the exact localization ring pushout; no affine arc or
replacement of the second X′ principal open is involved. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HigherReconstruction.D5ActualAffine
open W4Universal HROriginalFirstWire HROriginalFirstWireOffVGlobal HROriginalSecondOffEight
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K]

def originalOldWireBXDen : OriginalOldWireB K :=
  originalOldWireBRead K (oldVX K)

abbrev OriginalOldWireBX := Localization.Away (originalOldWireBXDen K)

abbrev originalOldWireBXLabel : SecondOffLabel := some (.inr false)

def originalOldWireBXToOffX :
    Spec (CommRingCat.of (OriginalOldWireBX K)) ⟶ originalSecondOffDomain K originalOldWireBXLabel :=
  exactSpecMap (nativeActualAwayRingMap (originalOldWireBRead K) (oldVX K))

theorem originalOldWireBX_to_v :
    exactPrincipalSpec (originalOldWireBXDen K) ≫ exactSpecMap (originalOldWireBRead K) =
      originalOldWireBXToOffX K ≫ exactPrincipalSpec (oldVX K) :=
  (nativeSpec_of_ring_pushout
    (nativeActualAwayRingIsPushout (originalOldWireBRead K) (oldVX K))).w.symm

theorem originalOldWireBX_same_first :
    exactPrincipalSpec (originalOldWireBXDen K) ≫ originalFirstWireOnB K =
      originalOldWireBXToOffX K ≫ originalSecondOffOpen K originalOldWireBXLabel := by
  calc
    _ = (exactPrincipalSpec (originalOldWireBXDen K) ≫ exactSpecMap (originalOldWireBRead K)) ≫
        originalOldVIntoFirst K := by rw [Category.assoc, originalOldWireBRead_to_first]
    _ = (originalOldWireBXToOffX K ≫ exactPrincipalSpec (oldVX K)) ≫ originalOldVIntoFirst K :=
      congrArg (fun j => j ≫ originalOldVIntoFirst K) (originalOldWireBX_to_v K)
    _ = _ := by rw [Category.assoc]; rfl

#print axioms originalOldWireBX_to_v
#print axioms originalOldWireBX_same_first
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
