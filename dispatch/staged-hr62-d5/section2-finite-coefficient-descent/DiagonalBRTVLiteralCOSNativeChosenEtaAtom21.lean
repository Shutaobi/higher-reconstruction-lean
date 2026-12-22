import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalEtaAtom21
import HigherReconstruction.DiagonalBRTVLiteralCOSChosenBlockRead21

/-! The two original chosen coordinate reads, now on the literal
normalized-cobar eta atom and the actual native evaluators. The ambient
read keeps the selected family restriction and its original corner map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap BarNormalizedDefect
open HHPrimitive.Anchor ContactDescent.Small FiniteTw
open FormalDiagonalHessian DiagonalMixed
variable {k A O : Type} [Field k] {J : ℤ → Type}
  {C : Category.{0,0,1} k} {objects : O → C.Obj} {m : Ops k (Sigma J)}

section Koszul
variable {I : Type} [Fintype I] [DecidableEq I] [∀ n, Fintype (J n)]

theorem nativeKoszulEval_etaAtom21 (S : SideData k I false J)
    (V : S.FullValid m) (hm : Minimal (susp J) m) (j : J 0)
    (e : UnitRows (⟨0,j⟩ : Sigma J) S.out)
    (sc : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (n : ℤ) (i : J n) :
    (nativeBlockEvalMorphism21 (koszul S) j (left_dg S V hm j e) sc).f.app n
      ((normalizedCobEta21 (⟨0,j⟩ : Sigma J) sc).app n (atom (k:=k) n i)) =
        (fullFirst S V hm).app n (atom (k:=k) n i) :=
  (nativeBlockEvalMorphism_etaAtom21 (koszul S) j (left_dg S V hm j e) sc n i).trans
    (koszulChosenSingletonBlock21 S V hm j e n i)
end Koszul

section Ambient
variable {H : Incidence A O} {g : A → ℤ} {unit : O → A} {a : Ops k A}
  {W : Objectwise H g unit a} {U : UniversalFamily g unit a W C objects}
  {D : Grid C objects} {t : O}

theorem nativeAmbientEval_etaAtom21 (F : Whole D U)
    (P : AnchoredArrow k A (Sigma J) H t) (V : P.Valid g (susp J))
    (same : P.base = a) (j : J 0)
    (st : Strict (⟨0,j⟩ : Sigma J) (W.corner_unit t) P.arrow)
    (sc : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) P.source) (n : ℤ) (i : J n) :
    (nativeBlockEvalMorphism21 (ambient D t) j (right_dg F P V same st) sc).f.app n
      ((normalizedCobEta21 (⟨0,j⟩ : Sigma J) sc).app n (atom (k:=k) n i)) =
        ((U.r t t).comp (cornerFirst P g V)).app n (atom (k:=k) n i) :=
  (nativeBlockEvalMorphism_etaAtom21 (ambient D t) j (right_dg F P V same st) sc n i).trans
    (ambientChosenSingletonBlock21 F P V same j st n i)
end Ambient

#print axioms nativeKoszulEval_etaAtom21
#print axioms nativeAmbientEval_etaAtom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
