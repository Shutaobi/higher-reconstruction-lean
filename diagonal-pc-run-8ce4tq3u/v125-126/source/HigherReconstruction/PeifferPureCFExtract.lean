import HigherReconstruction.PeifferPureCFProbe
import HigherReconstruction.HHBarUnfoldLaws
import HigherReconstruction.HHBarUnfoldLaurent
import HigherReconstruction.HHBarCFActual

/-! Extract the same weighted symbol, without inserting another Taylor factorial. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option maxHeartbeats 2100000
set_option maxRecDepth 5400

variable {k A : Type*} [Field k] {g : A → ℤ} {m : List A → Letters k A}

theorem Parity.square_even_reflect (cm : Parity g g 1 m)
    (h : (insertionBar (wt false g) (lift false g g 1 m)).comp
      (insertionBar (wt false g) (lift false g g 1 m)) = 0) :
    (insertionBar g m).comp (insertionBar g m) = 0 := by
  apply ext_word
  intro w
  have hv : collapse false g (word (k:=k) (plain w)) = word w := by
    rw [collapse_word,cross_plain,sign_zero,one_smul,plain_fst]
  have e := congrArg (collapse false g) (LinearMap.congr_fun h (word (plain w)))
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    cm.collapse_insert,cm.collapse_insert,hv] at e
  simpa only [LinearMap.comp_apply,LinearMap.zero_apply] using e

end HigherReconstruction.Characteristic.Unfold

namespace HigherReconstruction.Characteristic.Unfold.CF
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open scoped Classical
variable {k A Z : Type*} [Field k] [Fintype A] {g : A → ℤ}
  {m : List A → Letters k A} {p : List A → A → MvPolynomial Z k}
theorem evaluated_square_zero (h : (insertionBar g m).comp (insertionBar g m) = 0)
    (w : List A) (c : A) :
    ∑ site ∈ (insertionSites w).toFinset, koszulSign k (degree g site.1) *
      ∑ a : A, m site.2.1 a * m (site.1 ++ [a] ++ site.2.2) c = 0 := by
  have e := congrArg (fun f : Words k A →ₗ[k] Words k A => corestrict.comp f) h
  change corestrict.comp ((insertionBar g m).comp (insertionBar g m)) = corestrict.comp 0 at e
  rw [← LinearMap.comp_assoc, HigherReconstruction.BarNormalizedDefect.corestrict_insertion,
    LinearMap.comp_zero] at e
  have z := LinearMap.congr_fun e (word w)
  rw [LinearMap.comp_apply, insertionBar_word, map_list_sum, List.map_map,
    LinearMap.zero_apply, ← List.sum_toFinset _ (insertionSites_nodup _)] at z
  have t := congrArg (fun v : Letters k A => v c) z
  simpa only [Finsupp.finset_sum_apply,Finsupp.zero_apply,Function.comp_def,project_site] using t


theorem eval_polynomial_zero (x : Z → k)
    (v : ∀ w a, MvPolynomial.aeval x (p w a) = m w a)
    (h : (insertionBar g m).comp (insertionBar g m) = 0) (w : List A) (c : A) :
    MvPolynomial.aeval x (polynomial g p w c) = 0 := by
  simp only [polynomial,map_sum,map_mul,v,MvPolynomial.aeval_C,
    Algebra.algebraMap_self,RingHom.id_apply]
  exact evaluated_square_zero h w c

theorem polarized_of_polynomial_zero (h : ∀ w c, polynomial g p w c = 0) :
    Polarized g p := by
  intro w c Q
  have z := congrArg (MvPolynomial.coeff Q) (h w c)
  simp only [polynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_zero] at z
  simp only [MvPolynomial.coeff_mul] at z
  exact z

end HigherReconstruction.Characteristic.Unfold.CF

namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold

universe u z
variable {k I : Type u} {K : Type z} [Field k] [CharZero k] [Field K] [Fintype I] [DecidableEq I]
  {T : Palette k I} (D : Family K T)
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

theorem Family.polarized_of_cubic_squares
    (h : ∀ f : P k I, f ∈ IsLocalRing.maximalIdeal (P k I)^3 →
      (insertionBar T.g (D.actual f).m).comp (insertionBar T.g (D.actual f).m) = 0) :
    D.A4 := by
  letI := alphabet T
  apply CF.polarized_of_polynomial_zero
  intro w c
  apply zero_of_all_cubic
  intro f hf
  exact CF.eval_polynomial_zero (specialize f) (D.evaluation f) (h f hf) w c

#print axioms HigherReconstruction.Characteristic.Unfold.Parity.square_even_reflect
#print axioms Family.polarized_of_cubic_squares
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular

