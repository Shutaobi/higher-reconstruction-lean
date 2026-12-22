import HigherReconstruction.PeifferPresentation
import HigherReconstruction.LHMiddle
import HigherReconstruction.HHPrimitiveBinary
import HigherReconstruction.KUChain

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
  HHArityCone HHBarMap HHBarMap.DGSide HHPrimitive
open scoped TensorProduct

universe u
variable {k : Type u} [Field k] {X : Anchor.Live k} {P : Anchor.Local.Coordinates X}
  (F : Anchor.Local.Fibre P)

private def upRead51 : Words k F.frame.I →ₗ[k] X.val.T :=
  P.take.comp (expand F.up.f)

private theorem upReadWord51 (w : List F.frame.I) :
    upRead51 F (word w) = match w with
      | [] => 0
      | a :: v => P.r (F.up.f (a :: v)) := by
  rw [upRead51, Anchor.Local.Coordinates.take, LinearMap.comp_assoc,
    corestrict_expand, LinearMap.comp_apply, taylor_word]
  cases w with
  | nil => exact map_zero _
  | cons a v => rfl

private theorem upReadLetter51 (v : Letters k F.frame.I) :
    upRead51 F (letter v) = P.r (unary F.up.f v) := by
  rw [upRead51, Anchor.Local.Coordinates.take, LinearMap.comp_assoc,
    corestrict_expand, LinearMap.comp_apply, ContactDescent.Small.SelectedCells.Rectifier.taylor_one]
  rfl

private theorem upEquation51 :
    (upRead51 F).comp (insertionBar F.frame.wt F.m) =
      -(X.val.d.comp (upRead51 F)) + quadratic F.frame.wt (upRead51 F) := by
  have hc : (expand F.up.f).comp (insertionBar F.frame.wt F.m) =
      P.differential.comp (expand F.up.f) := by
    rw [← F.bar]
    exact F.up.chain
  rw [upRead51, LinearMap.comp_assoc, hc, ← LinearMap.comp_assoc, P.twisting,
    LinearMap.add_comp, LinearMap.neg_comp, LinearMap.comp_assoc, quadratic, quadratic,
    conv_pre _ _ _ (expand_is_coalgebra F.up.f), LinearMap.comp_assoc,
    parity_expand F.up.grade, LinearMap.comp_assoc]

theorem fibreUpBinaryBoundary51 (a b : F.frame.I) :
    P.r (unary F.up.f (F.m [a,b])) =
      -X.val.d (P.r (F.up.f [a,b])) +
      koszulSign k (F.frame.wt a) • (P.r (F.up.f [a]) * P.r (F.up.f [b])) := by
  have hq : quadratic F.frame.wt (upRead51 F) (word [a,b]) =
      koszulSign k (F.frame.wt a) • (P.r (F.up.f [a]) * P.r (F.up.f [b])) := by
    simp [quadratic_word, splits, upReadWord51, degree]
  have h := LinearMap.congr_fun (upEquation51 F) (word [a,b])
  rw [LinearMap.comp_apply, HHPrimitive.insertion_pair _ F.minimal.unary,
    upReadLetter51, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    upReadWord51, hq] at h
  exact h

theorem fibreUpProjPair51 {A : Type u} [Ring A] [Algebra k A]
    (π : COS.Augmentation X.val A) (a b : F.frame.I) (ha : F.frame.wt a = -1) :
    π.π (P.r (unary F.up.f (F.m [a,b]))) =
      -(π.π (P.r (F.up.f [a])) * π.π (P.r (F.up.f [b]))) := by
  simp only [fibreUpBinaryBoundary51 F a b, ha, sign_neg_one, neg_one_smul,
    map_add, map_neg, π.d, neg_zero, zero_add, map_mul]

variable {Λ : Type u} [Ring Λ] [Algebra k Λ]

theorem originalPeifferProjPair51 (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    {hW : Nontrivial (COS.H (full W) 0)}
    {P₀ : Anchor.Local.Coordinates (⟨full W, hW⟩ : Anchor.Live k)}
    (F₀ : Anchor.Local.Fibre P₀) (a b : F₀.frame.I) (ha : F₀.frame.wt a = -1) :
    let p := (aug W).toLinearMap.comp (P₀.r.toLinearMap.comp (unary F₀.up.f))
    p (F₀.m [a,b]) = -(p (Finsupp.single a 1) * p (Finsupp.single b 1)) := by
  change aug W (P₀.r (unary F₀.up.f (F₀.m [a,b]))) =
    -(aug W (P₀.r (unary F₀.up.f (Finsupp.single a 1))) *
      aug W (P₀.r (unary F₀.up.f (Finsupp.single b 1))))
  simpa only [unary_single] using (fibreUpProjPair51 F₀ (augmentation W) a b ha)

#print axioms fibreUpBinaryBoundary51
#print axioms fibreUpProjPair51
#print axioms originalPeifferProjPair51

end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
