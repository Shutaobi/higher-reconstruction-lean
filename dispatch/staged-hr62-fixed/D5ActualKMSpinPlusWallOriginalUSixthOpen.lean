import D5ActualKMSpinPlusWallUSixthBase
import D5GeoKMUniversalSixthActualElimination

/-! The actual U sixth chart receives a morphism from the original
spin-plus U affine line cut at its **literal** P_u H. This is a
map out of the precise original OldUPrincipal ring, not an
unrelated affine or pointwise construction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

abbrev ActualKMSpinPlusWallUSixthOpen :=
  Localization.Away (actualKMSpinPlusWallUSixthDenom K)

def actualKMSpinPlusWallUSixthBaseToOpen : OldUBase K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)).comp
    (actualKMSpinPlusWallUSixthBaseRead K)

private theorem actualKMSpinPlusWallUSixthDenom_isUnit :
    IsUnit (actualKMSpinPlusWallUSixthBaseToOpen K (oldUPu K * oldUH K)) :=
  IsLocalization.Away.algebraMap_isUnit (S := ActualKMSpinPlusWallUSixthOpen K)
    (actualKMSpinPlusWallUSixthDenom K)

def actualKMSpinPlusWallUSixthOpenRead : OldUBasePuH K →+* ActualKMSpinPlusWallUSixthOpen K :=
  IsLocalization.Away.lift (S := OldUBasePuH K) (g := actualKMSpinPlusWallUSixthBaseToOpen K)
    (oldUPu K * oldUH K) (actualKMSpinPlusWallUSixthDenom_isUnit K)

theorem actualKMSpinPlusWallUSixthOpenRead_base (a : OldUBase K) :
    actualKMSpinPlusWallUSixthOpenRead K (oldUBasePuHRead K a) = actualKMSpinPlusWallUSixthBaseToOpen K a :=
  IsLocalization.Away.lift_eq (S := OldUBasePuH K) (g := actualKMSpinPlusWallUSixthBaseToOpen K)
    (oldUPu K * oldUH K) (actualKMSpinPlusWallUSixthDenom_isUnit K) a

variable [CharZero K]

def actualKMSpinPlusWallOriginalUSixthRead : OldUPrincipal K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (actualKMSpinPlusWallUSixthOpenRead K).comp (oldUPuEliminationEquiv K).toRingHom

theorem actualKMSpinPlusWallOriginalUSixthRead_base (a : OldUBase K) :
    actualKMSpinPlusWallOriginalUSixthRead K (oldUBaseToPu K a) =
      actualKMSpinPlusWallUSixthBaseToOpen K a :=
  (congrArg (fun z : OldUBasePuH K => actualKMSpinPlusWallUSixthOpenRead K z)
    (oldUPuElimination_read K a)).trans (actualKMSpinPlusWallUSixthOpenRead_base K a)

#print axioms actualKMSpinPlusWallUSixthOpenRead_base
#print axioms actualKMSpinPlusWallOriginalUSixthRead_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
