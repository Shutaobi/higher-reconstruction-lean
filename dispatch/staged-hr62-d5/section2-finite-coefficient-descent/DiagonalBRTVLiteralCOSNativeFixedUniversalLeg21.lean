import HigherReconstruction.DiagonalBRTVLiteralCOSNativeChosenEtaSquare21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaQuasiNative21

/-! On one original selected end, both strict arms start at exactly
the native normalized cobar and its eta. The supplied whole mixed unit
and its exact rho on this end are unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap BarNormalizedDefect
open HHPrimitive.Anchor ContactDescent.Small FiniteTw
open FormalDiagonalHessian DiagonalMixed
variable {k A O I : Type} [Field k] {J : ℤ → Type} [∀ n, Fintype (J n)]
  [Fintype I] [DecidableEq I] {C : Category.{0,0,1} k} {objects : O → C.Obj}
  {H : Incidence A O} {g : A → ℤ} {unit : O → A} {a : Ops k A}
  {W : Objectwise H g unit a} {U : UniversalFamily g unit a W C objects}
  {D : Grid C objects} {t : O}

def nativeSelectedFixedUniversalLeg21 (F : Whole D U) (P : AnchoredArrow k A (Sigma J) H t)
    (v : P.Valid g (susp J)) (S : SideData k I false J) (q : S.FullValid P.source)
    (same : P.base = a) (j : J 0)
    (uS : UnitRows (⟨0,j⟩ : Sigma J) S.out)
    (st : Strict (⟨0,j⟩ : Sigma J) (W.corner_unit t) P.arrow)
    (sc : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) P.source) :
    FixedUniversalLeg P g v S q C objects (U.r t t) where
  Q := normalizedCobDGA21 (⟨0,j⟩ : Sigma J) sc
  eta := normalizedCobEta21 (⟨0,j⟩ : Sigma J) sc
  eta_quasi := normalizedCobEta_quasi_native21 (⟨0,j⟩ : Sigma J) sc
  left := nativeBlockEvalMorphism21 (koszul S) j (left_dg S q v.minimal j uS) sc
  right := nativeBlockEvalMorphism21 (ambient D t) j (right_dg F P v same st) sc
  leftSquare := nativeKoszulEval_eta_square21 S q v.minimal j uS sc
  rightSquare := nativeAmbientEval_eta_square21 F P v same j st sc

#print axioms nativeSelectedFixedUniversalLeg21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
