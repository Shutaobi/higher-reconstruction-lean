import HigherReconstruction.HRFormsProfileMap

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m n l f : ℕ}

variable (T : Series P W) (t : Fin r → ℤ) (h : 0<r)

theorem total_pull (θ : Fin (l+1) → Fin (n+1)) (f : ℕ)
    (x : ∀ i, TotalInputs k I W t n i) :
    changeForm (U:=Forms k n) (V:=Forms k l) (towerOut P W ((∑ i, t i)-f))
      (downOut P W ((∑ i, t i)-f)) (pull k θ).toLinearMap
      (totalRow T t h n f x) =
    totalRow T t h l f (totalPull t θ x) := by
  simp only [totalRow,MultilinearMap.sum_apply,map_sum,profile_pull]

theorem profile_depth (u : Profiles r f) (x : ∀ i, TotalInputs k I W t n i)
    (a : Fin r → ℕ) (hx : ∀ i e, (x i e).val (a i) = 0) (bound : m < ∑ i, (a i+1)) :
    (profileRow T t h n u x).val m = 0 := by
  rw [profile_at]
  apply alignOut_zero
  exact completed_depth T (t-extDegrees u) (extDegrees u) h
    (fun i => x i (u.val i).val) a (fun i => hx i (u.val i).val) bound

theorem total_depth (f : ℕ) (x : ∀ i, TotalInputs k I W t n i)
    (a : Fin r → ℕ) (hx : ∀ i e, (x i e).val (a i) = 0) (bound : m < ∑ i, (a i+1)) :
    (totalRow T t h n f x).val m = 0 := by
  change HRForms.project (U:=Forms k n) (towerOut P W ((∑ i, t i)-f))
      (downOut P W ((∑ i, t i)-f)) m (totalRow T t h n f x) = 0
  rw [totalRow,MultilinearMap.sum_apply,map_sum]
  exact Finset.sum_eq_zero fun u _ => profile_depth T t h u x a hx bound

theorem profile_degree (u : Profiles r f) (x : ∀ i, TotalInputs k I W t n i) (m : ℕ) :
    (profileRow T t h n u x).val m ∈
      LinearMap.range ((piece k n f).subtype.lTensor (towerOut P W ((∑ i, t i)-f) m)) := by
  rw [profile_at]
  apply alignOut_image (profile_sum t u) (ext_sum u)
  exact signed_degree (t-extDegrees u) (extDegrees u) ((coded T (t-extDegrees u) h).raw m)
    (n:=n) (fun i => (x i (u.val i).val).val m)

theorem total_degree (f : ℕ) (x : ∀ i, TotalInputs k I W t n i) :
    let G := towerOut P W ((∑ i, t i)-f)
    let down := downOut P W ((∑ i, t i)-f)
    let S := piece k n f
    ∃! y : coherent G down S, changeForm G down S.subtype y = totalRow T t h n f x := by
  intro G down S
  apply (arrays P W ((∑ i, t i)-f)).in_piece
  intro m
  change HRForms.project (U:=Forms k n) G down m (totalRow T t h n f x) ∈ _
  rw [totalRow,MultilinearMap.sum_apply,map_sum]
  exact Submodule.sum_mem _ fun u _ => profile_degree T t h u x m

#print axioms total_degree
#print axioms total_pull
#print axioms total_depth
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
