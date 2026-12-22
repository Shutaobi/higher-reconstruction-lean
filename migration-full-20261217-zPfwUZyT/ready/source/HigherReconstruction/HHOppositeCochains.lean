import HigherReconstruction.HHOppositeModel
import HigherReconstruction.HHLinearEvaluation

/-!
# Signed reversal of both coefficient actions

A linear identification swapping the two actions is turned into a chain
isomorphism by the actual tensor-word reversal. Neither endpoint is dropped:
the minus sign on a singleton and the sign from passing the remaining
inputs are needed to exchange the left and right terms.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap MulOpposite
noncomputable section
variable {k A R V W : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {D : Actions k R V} {D' : Actions k Rᵐᵒᵖ W}

/-- A map of coefficients exchanging the two actions, not a chain-map datum. -/
structure Swap (D : Actions k R V) (D' : Actions k Rᵐᵒᵖ W) where
  e : V ≃ₗ[k] W
  left : ∀ a x, D'.left (op a) (e x) = e (D.right a x)
  right : ∀ a x, D'.right (op a) (e x) = e (D.left a x)

def turn (g : A → ℤ) (e : V ≃ₗ[k] W) (φ : Words k A →ₗ[k] V) : Words k A →ₗ[k] W :=
  e.toLinearMap.comp (φ.comp (rev k g))

theorem turn_word (g : A → ℤ) (e : V ≃ₗ[k] W) (φ : Words k A →ₗ[k] V) (w : List A) :
    turn g e φ (word w) = e (sign k g w • φ (word w.reverse)) := by
  rw [turn,LinearMap.comp_apply,LinearMap.comp_apply,rev_word,map_smul]
  rfl

theorem turn_mem (g : A → ℤ) (e : V ≃ₗ[k] W) {u : A} {p : ℤ}
    {φ : Words k A →ₗ[k] V} (hq : φ ∈ cochains k V g u p) :
    turn g e φ ∈ cochains k W g u p := by
  apply mem_cochains.mpr
  intro w hw
  rw [turn_word, mem_cochains.mp hq _ (by simpa using hw), smul_zero, map_zero]

theorem turn_twice (g : A → ℤ) (e : V ≃ₗ[k] W) (φ : Words k A →ₗ[k] V) :
    turn g e.symm (turn g e φ) = φ := by
  apply LinearMap.ext
  intro x
  change e.symm (e (φ (rev k g (rev k g x)))) = _
  rw [rev_twice, LinearEquiv.symm_apply_apply]

def turnIso (g : A → ℤ) (u : A) (e : V ≃ₗ[k] W) (p : ℤ) :
    cochains k V g u p ≃ₗ[k] cochains k W g u p where
  toFun φ := ⟨turn g e φ.val, turn_mem _ _ φ.property⟩
  invFun φ := ⟨turn g e.symm φ.val, turn_mem _ _ φ.property⟩
  left_inv φ := Subtype.ext (turn_twice _ _ φ.val)
  right_inv φ := Subtype.ext (turn_twice _ e.symm φ.val)
  map_add' φ ψ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add e _ _
  map_smul' a φ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_smul e _ _

namespace Swap
variable (T : Swap D D') (M : Model k A R)

theorem swap_left (φ : Words k A →ₗ[k] V) (w : List A) :
    conv D'.left (model M).τ (turn M.g T.e φ) (word w) =
      - T.e (conv D.right.flip (φ.comp (parity M.g)) M.τ (rev k M.g (word w))) := by
  cases w with
  | nil =>
    rw [conv_τ_left_nil,rev_word,map_smul,List.reverse_nil,conv_τ_right_nil,
      smul_zero,map_zero,neg_zero]
  | cons a w =>
    rw [conv_τ_left, op_proj, turn_word, T.left, rev_word, map_smul (conv D.right.flip (φ.comp (parity M.g)) M.τ), List.reverse_cons,
      right_term, degree_reverse]
    by_cases ha : M.g a = -1
    · rw [sign_cons _ _ _ ha, map_smul, neg_mul, neg_smul, mul_comm (koszulSign k _),
        mul_smul, sign_smul_involutive, map_neg, neg_neg]
    · simp [M.projGrade a ha]

theorem swap_right (φ : Words k A →ₗ[k] V) (w : List A) :
    conv D'.right.flip ((turn M.g T.e φ).comp (parity (model M).g)) (model M).τ (word w) =
      - T.e (conv D.left M.τ φ (rev k M.g (word w))) := by
  cases w using List.reverseRecOn with
  | nil =>
    rw [conv_τ_right_nil,rev_word,map_smul,List.reverse_nil,conv_τ_left_nil,smul_zero,
      map_zero,neg_zero]
  | append_singleton w a =>
    rw [right_term, op_proj, turn_word, T.right, rev_word, map_smul (conv D.left M.τ φ),
      List.reverse_append, List.reverse_singleton, List.singleton_append, conv_τ_left]
    by_cases ha : M.g a = -1
    · rw [sign_snoc _ _ _ ha, map_smul, ← map_smul T.e, neg_mul, neg_smul, mul_smul,
        map_neg, neg_neg]
      rfl
    · simp [M.projGrade a ha]

theorem delta_turn (φ : Words k A →ₗ[k] V) :
    delta (model M) D' (turn M.g T.e φ) = turn M.g T.e (delta M D φ) := by
  apply ext_word
  intro w
  rw [delta_eq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    T.swap_left, T.swap_right]
  change T.e (φ (rev k M.g ((model M).b (word w)))) + _ - _ =
    T.e (delta M D φ (rev k M.g (word w)))
  rw [op_b,delta_eq,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_sub,map_add]
  abel

def chain : (linearBar M D).Hom (linearBar (model M) D') where
  app p := (turnIso M.g M.u T.e p).toLinearMap
  comm _ φ := Subtype.ext (T.delta_turn M φ.val).symm

def comparison (p : ℤ) : HH M D p ≃ₗ[k] HH (model M) D' p :=
  (T.chain M).comparison (p-1) (componentwise_bijective (T.chain M).forget
    (fun q => (turnIso M.g M.u T.e q).bijective) (p-1))

end Swap
end
end HigherReconstruction.HHArityCone.Opposite
