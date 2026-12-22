import HigherReconstruction.DiagonalBRTVActualNativeSESProjection31
import HigherReconstruction.DiagonalBRTVNativeWordChainQuasiRead31
import HigherReconstruction.DiagonalBRTVTableTestPostTarget31

/-! The exact kernel-cokernel-residue triangle is represented in the actual
native word dg singularity table. Both ordinary arrows are unchanged as
strict zero-length cycles. The change of cone endpoint is the literal
augmentation of the cone of the inclusion, inverted by native quasi. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open FiniteQuotient
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)
local notation "Kα" => object (actualOriginalPVKernelCoh31 s h hb)
local notation "Cα" => object (s.cokernel (PointRecovery.point hb))
local notation "Rα" => object (Coh.residue R)
local notation "Kₚ" => nativePerfectK31 R
local notation "T" => nativeWordTable31 k Kₚ

def actualNativeWordSES31 : (T).Test Kα Cα Rα :=
  (nativeWordRawChainConeTest31 k Kₚ (actualNativeSESInclusion31 s h hb)).postTarget31
    (nativeWordChainCycle31 k Kₚ (actualNativeSESProjection31 s h hb))

theorem actualNativeWordSES_represents31 : (actualNativeWordSES31 s h hb).represents :=
  Table.Test.postTarget_represents31 _ _
    (nativeWordRawChainConeTest_represents31 k Kₚ (actualNativeSESInclusion31 s h hb))
    (nativeWordChainCycle_invertible_of_quasi31 k
      (actualNativeSESProjection31 s h hb) (actualNativeSESProjection_quasi31 s h hb))

theorem actualNativeWordSES_inclusion31 :
    (actualNativeWordSES31 s h hb).f =
      nativeWordChainCycle31 k Kₚ (actualNativeSESInclusion31 s h hb) :=
  nativeWordRawChainConeTest_f31 k Kₚ (actualNativeSESInclusion31 s h hb)

theorem actualNativeWordSES_alpha31 :
    (actualNativeWordSES31 s h hb).i =
      nativeWordChainCycle31 k Kₚ (SYStalk.SelectedFirstLocalization.selectedArrow s h hb) := by
  change (T).zcomp (zero_add 0) (nativeWordChainCycle31 k Kₚ (actualNativeSESProjection31 s h hb))
    (nativeWordRawChainConeTest31 k Kₚ (actualNativeSESInclusion31 s h hb)).i =
      nativeWordChainCycle31 k Kₚ (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)
  rw [nativeWordRawChainConeTest_i31]
  change (T).zcomp (zero_add 0) (nativeWordChainCycle31 k Kₚ (actualNativeSESProjection31 s h hb))
    (nativeWordChainCycle31 k Kₚ (actualNativeSESIntoCone31 s h hb)) =
      nativeWordChainCycle31 k Kₚ (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)
  rw [nativeWordChainCycle_comp31, actualNativeSESProjection_comp31]

#print axioms actualNativeWordSES31
#print axioms actualNativeWordSES_represents31
#print axioms actualNativeWordSES_inclusion31
#print axioms actualNativeWordSES_alpha31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
