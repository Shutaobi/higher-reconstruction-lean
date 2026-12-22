import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCut31
import HigherReconstruction.DiagonalSection31CFActualExactWeightSourceFromCut31
import HigherReconstruction.DiagonalNormalFilteredFirst

/-! The given ordinary HKR cut and the actual finite unary CF transfer
use exactly the same sign, normalized word tensor and Laurent row. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped Classical

theorem unrestrictedEvenCutFirstPiece31 (P : Palette k I) (o : Labels I)
    (W : ℕ) (d a e : ℤ) (x : (source k I e ({a} : Set ℤ)).X d) :
    firstPiece P o W (-(W:ℤ)*a+e) d (unrestrictedSourcePoly31 o W d a e x) =
      (evenSliceSigned31 P d a e ((first P e ({a} : Set ℤ)).app d x)).val := by
  let c := -(W:ℤ)*a+e
  let q := unrestrictedSourcePoly31 o W d a e x
  let f := (first P e ({a} : Set ℤ)).app d x
  let F := evenSliceSigned31 P d a e f
  change firstPiece P o W c d q = F.val
  funext w
  induction w using List.ofFnRec with
  | h n v =>
    apply Finsupp.ext
    intro z
    let α := Taylor.changeExt P (List.ofFn v) z
    change (signedIso P W c d ((tailFirst P W c).app d (cutEquiv o W c d q))).val (List.ofFn v) z = F.val (List.ofFn v) z
    rw [first_array_at]
    change koszulSign k d * P.basic.repr
      ((CF.signedSection P d ((cutEquiv o W c d q α).val n)).val
        (letterTensor (P.basic ∘ v))) z = F.val (List.ofFn v) z
    have hq : cutEquiv o W c d q = unrestrictedSourceEmbed31 W d a e x :=
      unrestrictedSourcePoly_cut31 o W d a e x
    rw [hq,unrestrictedSourceEmbed_at31]
    by_cases hα : α = e
    · rw [if_pos hα]
      change _ = (koszulSign k d • (letters P d f.val).val) (List.ofFn v) z
      rw [Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul,letters_at,← readLarge_at,
        show f = (first P e ({a} : Set ℤ)).app d x from rfl,first_at P x]
      rfl
    · have hz : F.val (List.ofFn v) z = 0 := by
        by_contra hn
        exact hα ((F.property.2 (List.ofFn v) z (Finsupp.mem_support_iff.mpr hn)).2.2)
      let c₀ := if α = e then x.val n else 0
      let S := CF.signedSection (n:=n) P d
      have hc₀ : c₀ = 0 := if_neg hα
      have hc : S c₀ = 0 := (congrArg (fun c => S c) hc₀).trans S.map_zero
      have hδ : (S c₀).val (letterTensor (P.basic ∘ v)) = 0 :=
        congrArg (a:=S c₀) (fun u => u.val (letterTensor (P.basic ∘ v))) hc
      have hL : koszulSign k d *
          P.basic.repr ((S c₀).val (letterTensor (P.basic ∘ v))) z = 0 :=
        (congrArg (fun u : Exterior k I => koszulSign k d * P.basic.repr u z) hδ).trans (by
          rw [map_zero,Finsupp.zero_apply,mul_zero])
      exact hL.trans hz.symm

#print axioms unrestrictedEvenCutFirstPiece31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
