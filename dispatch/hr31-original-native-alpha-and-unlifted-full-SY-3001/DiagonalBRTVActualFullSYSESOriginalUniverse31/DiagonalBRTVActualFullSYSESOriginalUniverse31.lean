import HigherReconstruction.DiagonalBRTVActualFullSYSES31
import HigherReconstruction.DiagonalBRTVTableHomLiftTest31

/-! The same SES test and same literal Θ arrows in the full singular
Yoneda table's original Hom universes, without any ULift in its statement. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open FiniteQuotient
open BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)
local notation "Kₚ" => nativePerfectK31 R
local notation "Kα" => object (actualOriginalPVKernelCoh31 s h hb)
local notation "Cα" => object (s.cokernel (PointRecovery.point hb))
local notation "Rα" => object (Coh.residue R)
local notation "Inc" => actualNativeSESInclusion31 s h hb

def actualFullSYSESOriginalUniverse31 : (actualSYTable31 k (R:=R)).Test Kα Cα Rα :=
  TableHomLift31.downTest31 (actualFullSYSES31 s h hb)

theorem actualFullSYSESOriginalUniverse_represents31 :
    (actualFullSYSESOriginalUniverse31 s h hb).represents :=
  TableHomLift31.downTest_represents31 _ (actualFullSYSES_represents31 s h hb)

theorem actualFullSYSESOriginalUniverse_f31 :
    (actualFullSYSESOriginalUniverse31 s h hb).f.val =
      actualSYThetaOnZero31 k Kₚ Kα Cα 0 (ULift.up (ofChain (A:=Kα) (B:=Cα) Inc).val) :=
  congrArg ULift.down (actualFullSYSES_f_literalTheta31 s h hb)

theorem actualFullSYSESOriginalUniverse_i31 :
    (actualFullSYSESOriginalUniverse31 s h hb).i.val =
      actualSYThetaOnZero31 k Kₚ Cα Rα 0 (ULift.up
        (ofChain (A:=Cα) (B:=Rα) (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)).val) :=
  congrArg ULift.down (actualFullSYSES_i_literalTheta31 s h hb)

#print axioms actualFullSYSESOriginalUniverse31
#print axioms actualFullSYSESOriginalUniverse_represents31
#print axioms actualFullSYSESOriginalUniverse_f31
#print axioms actualFullSYSESOriginalUniverse_i31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
