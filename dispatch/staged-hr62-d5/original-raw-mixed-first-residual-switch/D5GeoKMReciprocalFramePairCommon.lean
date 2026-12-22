import D5GeoKMReciprocalFramePairUnit
import HROriginalKMTwoAway

/-! The literal ratio pair cut is the two actual coefficient
localizations, with readback from the *same* original coefficient
ring. Swapping the order gives the genuine two-sided comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ReciprocalFrame.PairAway

universe u
variable {R : Type u} [CommRing R] (x : Fin 4 → R) (f g : Fin 4 → Bool)

abbrev RatioCut := Localization.Away (mark x f g)
abbrev CoeffCut := HROriginalKMTwoAway.Twice (flipDenominator x f) (flipDenominator x g)
abbrev coeffMark : FlipLocalization x f := algebraMap R (FlipLocalization x f) (flipDenominator x g)

private def ratioToCoeff : RatioCut x f g →+* CoeffCut x f g :=
  IsLocalization.Away.lift (S := RatioCut x f g)
    (g := algebraMap (FlipLocalization x f) (CoeffCut x f g)) (mark x f g)
    ((unit_mark_iff x f g _).mpr
      (IsLocalization.Away.algebraMap_isUnit (S := CoeffCut x f g) (coeffMark x f g)))

private def coeffToRatio : CoeffCut x f g →+* RatioCut x f g :=
  IsLocalization.Away.lift (S := CoeffCut x f g)
    (g := algebraMap (FlipLocalization x f) (RatioCut x f g)) (coeffMark x f g)
    ((unit_mark_iff x f g _).mp
      (IsLocalization.Away.algebraMap_isUnit (S := RatioCut x f g) (mark x f g)))

private theorem ratioToCoeff_read (z : FlipLocalization x f) :
    ratioToCoeff x f g (algebraMap (FlipLocalization x f) (RatioCut x f g) z) =
      algebraMap (FlipLocalization x f) (CoeffCut x f g) z :=
  IsLocalization.Away.lift_eq _ _ _

private theorem coeffToRatio_read (z : FlipLocalization x f) :
    coeffToRatio x f g (algebraMap (FlipLocalization x f) (CoeffCut x f g) z) =
      algebraMap (FlipLocalization x f) (RatioCut x f g) z :=
  IsLocalization.Away.lift_eq _ _ _

private theorem throughCoeff :
    (coeffToRatio x f g).comp (ratioToCoeff x f g) = RingHom.id (RatioCut x f g) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (mark x f g))
  apply RingHom.ext
  intro z
  change coeffToRatio x f g (ratioToCoeff x f g (algebraMap (FlipLocalization x f) (RatioCut x f g) z)) =
    algebraMap (FlipLocalization x f) (RatioCut x f g) z
  rw [ratioToCoeff_read, coeffToRatio_read]

private theorem throughRatio :
    (ratioToCoeff x f g).comp (coeffToRatio x f g) = RingHom.id (CoeffCut x f g) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coeffMark x f g))
  apply RingHom.ext
  intro z
  change ratioToCoeff x f g (coeffToRatio x f g (algebraMap (FlipLocalization x f) (CoeffCut x f g) z)) =
    algebraMap (FlipLocalization x f) (CoeffCut x f g) z
  rw [coeffToRatio_read, ratioToCoeff_read]

def toCoefficientPair : RatioCut x f g ≃+* CoeffCut x f g :=
  RingEquiv.ofRingHom (ratioToCoeff x f g) (coeffToRatio x f g) (throughRatio x f g) (throughCoeff x f g)

def ratioPairBase : R →+* RatioCut x f g :=
  (algebraMap (FlipLocalization x f) (RatioCut x f g)).comp (algebraMap R (FlipLocalization x f))

theorem toCoefficientPair_reads (z : FlipLocalization x f) :
    toCoefficientPair x f g (algebraMap (FlipLocalization x f) (RatioCut x f g) z) =
      algebraMap (FlipLocalization x f) (CoeffCut x f g) z :=
  ratioToCoeff_read x f g z

theorem toCoefficientPair_base (a : R) :
    toCoefficientPair x f g (ratioPairBase x f g a) =
      HROriginalKMTwoAway.base (flipDenominator x f) (flipDenominator x g) a :=
  toCoefficientPair_reads x f g (algebraMap R (FlipLocalization x f) a)

def ratioPairSwitch : RatioCut x f g ≃+* RatioCut x g f :=
  (toCoefficientPair x f g).trans ((HROriginalKMTwoAway.swap
    (flipDenominator x f) (flipDenominator x g)).trans (toCoefficientPair x g f).symm)

theorem ratioPairSwitch_base (a : R) : ratioPairSwitch x f g (ratioPairBase x f g a) = ratioPairBase x g f a := by
  change (toCoefficientPair x g f).symm (HROriginalKMTwoAway.swap (flipDenominator x f) (flipDenominator x g)
    (toCoefficientPair x f g (ratioPairBase x f g a))) = ratioPairBase x g f a
  rw [toCoefficientPair_base, HROriginalKMTwoAway.swap_read, ← toCoefficientPair_base x g f a,
    RingEquiv.symm_apply_apply]

#print axioms toCoefficientPair_reads
#print axioms toCoefficientPair_base
#print axioms ratioPairSwitch_base

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ReciprocalFrame.PairAway
