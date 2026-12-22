import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordDefectRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortQuarticBasisRows31
import HigherReconstruction.LQProof

/-! The original Forward relation on one four-letter basis word of
the actual short operator. Read the complete signed word and apply the
already checked native quartic balance on its identical degree frame. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

theorem originalShortBasisFlat_relationFour31 {p q r s : ℤ}
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let w : List (Sigma (J I)) := [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩,⟨s,o⟩]
    weigh G (insertionBar wgt (-m) (word w)) =
      -(Square.diff b (G w) + quadratic wgt G w) := by
  let a : Sigma (J I) := ⟨p,i⟩
  let d : Sigma (J I) := ⟨q,j⟩
  let e : Sigma (J I) := ⟨r,l⟩
  let f : Sigma (J I) := ⟨s,o⟩
  let w := [a,d,e,f]
  let n := originalShortQuarticBasisDegree31 a d e f
  let T := originalShortQuarticBasisTerms31 A a d e f
  let F₄ := originalShortF4BasisCochain31 A a d e f
  let C := originalShortM4BasisCoefficients31 A a d e f
  let L : (SideData.KoszulC b).X (n+1) →ₗ[k] Square.Flat k I := into b false (n+1)
  let full := L (A.s (n+1) C)
  have hs : (SideData.KoszulC b).d n F₄ + T.defect = A.s (n+1) C :=
    (originalShortQuarticBasis_balance31 A a d e f).2.2
  have hG : G w = into b false n F₄ := originalShortBasisFlat_quartic31 A a d e f
  have hd : Square.diff b (G w) = L ((SideData.KoszulC b).d n F₄) :=
    (congrArg (Square.diff b) hG).trans (into_diff b (e:=false) (n:=n) F₄).symm
  have hBalance : Square.diff b (G w) + L T.defect = full := by
    calc
      _ = L ((SideData.KoszulC b).d n F₄) + L T.defect :=
        congrArg (fun c : Square.Flat k I => c + L T.defect) hd
      _ = L ((SideData.KoszulC b).d n F₄ + T.defect) := (map_add L _ _).symm
      _ = _ := congrArg (⇑L) hs
  have hDef : quadratic wgt G w - weigh G (insertionBar wgt m (word w)) =
      L T.defect - full := originalQuarticWord_FlatDefect_read31 A i j l o
  have hz : (Square.diff b (G w) + quadratic wgt G w) -
      weigh G (insertionBar wgt m (word w)) = 0 := by
    calc
      _ = Square.diff b (G w) + (quadratic wgt G w -
        weigh G (insertionBar wgt m (word w))) := by abel
      _ = Square.diff b (G w) + (L T.defect - full) :=
        congrArg (fun c : Square.Flat k I => Square.diff b (G w) + c) hDef
      _ = (Square.diff b (G w) + L T.defect) - full := by abel
      _ = 0 := by rw [hBalance,sub_self]
  have heq : weigh G (insertionBar wgt m (word w)) =
      Square.diff b (G w) + quadratic wgt G w := (sub_eq_zero.mp hz).symm
  change weigh G (insertionBar wgt (-m) (word w)) =
    -(Square.diff b (G w) + quadratic wgt G w)
  rw [SelectedCells.FiniteTw.Composable.signed_insert,LinearMap.neg_apply,map_neg,heq]

#print axioms originalShortBasisFlat_relationFour31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
