import HigherReconstruction.HRFormsTower

/-! Scalar extension of a tower of cochain complexes, with signs in the
shifted convention. The two equations include the horizontal/vertical
commutator, not just square-zero on the original Lie components. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {n m : ℕ}
set_option maxHeartbeats 750000

structure Chain (k : Type) [Field k] where
  G : ℤ → Tower k
  δ : ∀ p m, (G p).G m →ₗ[k] (G (p+1)).G m
  lower : ∀ p {i j} (h : i≤j) x,
    (G (p+1)).down i j h (δ p j x) = δ p i ((G p).down i j h x)
  square : ∀ p m x, δ (p+1) m (δ p m x) = 0

namespace Chain
variable (G : Chain k) (p : ℤ)
variable {U V : Type} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

theorem lowered {i j : ℕ} (h : i≤j) (x : (G.G p).G j ⊗[k] U) :
    ((G.G (p+1)).down i j h).rTensor U ((G.δ p j).rTensor U x) =
      (G.δ p i).rTensor U (((G.G p).down i j h).rTensor U x) := by
  induction x with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | tmul v a => simp only [LinearMap.rTensor_tmul,G.lower]

def horizontal (U : Type) [AddCommGroup U] [Module k U] :
    (G.G p).Limit U →ₗ[k] (G.G (p+1)).Limit U where
  toFun x := ⟨fun m => (G.δ p m).rTensor U (x.val m),by
    intro i j h
    rw [lowered,x.property i j h]⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' t x := Subtype.ext (funext fun m => map_smul ((G.δ p m).rTensor U) t (x.val m))

theorem horizontal_at (x : (G.G p).Limit U) (m : ℕ) :
    (G.horizontal p U x).val m = (G.δ p m).rTensor U (x.val m) := rfl

theorem horizontal_sq (x : (G.G p).Limit U) :
    G.horizontal (p+1) U (G.horizontal p U x) = 0 := by
  apply Subtype.ext; funext m
  rw [horizontal_at,horizontal_at]
  change _ = 0
  generalize x.val m = z
  induction z with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b,add_zero]
  | tmul v a => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,G.square,TensorProduct.zero_tmul]

theorem horizontal_post (f : U →ₗ[k] V) (x : (G.G p).Limit U) :
    G.horizontal p V (changeForm (G.G p).G (G.G p).down f x) =
      changeForm (G.G (p+1)).G (G.G (p+1)).down f (G.horizontal p U x) := by
  apply Subtype.ext; funext m
  rw [horizontal_at,changeForm_at,changeForm_at,horizontal_at]
  generalize x.val m = z
  induction z with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | tmul => rfl

def verticalPart (n : ℕ) : Module.End k ((G.G p).Limit (Forms k n)) :=
  χ k p • changeForm (G.G p).G (G.G p).down (d k n)

theorem vertical_sq (x : (G.G p).Limit (Forms k n)) :
    G.verticalPart p n (G.verticalPart p n x) = 0 := by
  have h : (d k n).comp (d k n) = 0 := LinearMap.ext (fun z => d_square k z)
  have zero : changeForm (G.G p).G (G.G p).down (0 : Module.End k (Forms k n)) x = 0 := by
    apply Subtype.ext; funext m
    change _ = 0
    rw [changeForm_at,LinearMap.lTensor_zero,LinearMap.zero_apply]
  rw [verticalPart,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,changeForm_comp,h,
    zero,smul_zero,smul_zero]

theorem anti (x : (G.G p).Limit (Forms k n)) :
    G.horizontal p (Forms k n) (G.verticalPart p n x) +
      G.verticalPart (p+1) n (G.horizontal p (Forms k n) x) = 0 := by
  rw [verticalPart,verticalPart,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    horizontal_post,sign_step,neg_smul,add_neg_cancel]

theorem vertical_pull (θ : Fin (m+1) → Fin (n+1)) (x : (G.G p).Limit (Forms k n)) :
    changeForm (G.G p).G (G.G p).down (pull k θ).toLinearMap (G.verticalPart p n x) =
    G.verticalPart p m (changeForm (G.G p).G (G.G p).down (pull k θ).toLinearMap x) := by
  rw [verticalPart,verticalPart,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,changeForm_d]

#print axioms horizontal_at
#print axioms horizontal_sq
#print axioms horizontal_post
#print axioms vertical_sq
#print axioms anti
#print axioms vertical_pull
end Chain
end HigherReconstruction.HRForms
end
