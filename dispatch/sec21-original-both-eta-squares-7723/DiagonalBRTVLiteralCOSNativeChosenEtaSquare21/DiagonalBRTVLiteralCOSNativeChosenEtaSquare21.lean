import HigherReconstruction.DiagonalBRTVLiteralCOSNativeChosenEtaAtom21

/-! Expand the two checked chosen eta-atom reads by the original span
of each zeroCode degree. The resulting commutative squares use the
literal native dg morphisms, not chosen substitutes. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap BarNormalizedDefect
open HHPrimitive.Anchor ContactDescent.Small FiniteTw
open FormalDiagonalHessian DiagonalMixed
variable {k A O : Type} [Field k] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {C : Category.{0,0,1} k} {objects : O → C.Obj} {m : Ops k (Sigma J)}

private theorem nativeChosen_chain_eq_on_atoms21 {L : Cochain k}
    (F G : Chain (zeroCode k (susp J)) L)
    (h : ∀ (n : ℤ) (i : J n), F.app n (atom (k:=k) n i) = G.app n (atom (k:=k) n i)) :
    F = G := by
  have he : F.app = G.app := by
    funext n
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := span n x
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (a i • ·) (h n i))
  cases F
  cases G
  cases he
  rfl

section Koszul
variable {I : Type} [Fintype I] [DecidableEq I]

theorem nativeKoszulEval_eta_square21 (S : SideData k I false J)
    (V : S.FullValid m) (hm : Minimal (susp J) m) (j : J 0)
    (e : UnitRows (⟨0,j⟩ : Sigma J) S.out)
    (sc : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) :
    (nativeBlockEvalMorphism21 (koszul S) j (left_dg S V hm j e) sc).f.comp
      (normalizedCobEta21 (⟨0,j⟩ : Sigma J) sc) = fullFirst S V hm := by
  apply nativeChosen_chain_eq_on_atoms21
  intro n i
  exact nativeKoszulEval_etaAtom21 S V hm j e sc n i
end Koszul

section Ambient
variable {H : Incidence A O} {g : A → ℤ} {unit : O → A} {a : Ops k A}
  {W : Objectwise H g unit a} {U : UniversalFamily g unit a W C objects}
  {D : Grid C objects} {t : O}

theorem nativeAmbientEval_eta_square21 (F : Whole D U)
    (P : AnchoredArrow k A (Sigma J) H t) (V : P.Valid g (susp J))
    (same : P.base = a) (j : J 0)
    (st : Strict (⟨0,j⟩ : Sigma J) (W.corner_unit t) P.arrow)
    (sc : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) P.source) :
    (nativeBlockEvalMorphism21 (ambient D t) j (right_dg F P V same st) sc).f.comp
      (normalizedCobEta21 (⟨0,j⟩ : Sigma J) sc) =
        (U.r t t).comp (cornerFirst P g V) := by
  apply nativeChosen_chain_eq_on_atoms21
  intro n i
  exact nativeAmbientEval_etaAtom21 F P V same j st sc n i
end Ambient

#print axioms nativeKoszulEval_eta_square21
#print axioms nativeAmbientEval_eta_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
