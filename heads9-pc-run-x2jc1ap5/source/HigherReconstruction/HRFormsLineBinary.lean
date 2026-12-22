import HigherReconstruction.HRFormsLineCarrier
import HigherReconstruction.OddRoofDRCompleted

/- HRFormsLineFinite | source 3dbb96054c611941233cc05625cefee55a64b97e5294fdf44c840e8d81a5350f
The actual linear coefficient embeddings on the interval remain injective after tensoring; horizontal and vertical terms at each finite window agree with the polynomial differential and the chosen negative dt convention. -/

/-! At one cut, recover polynomial coefficients before passing to the limit.
The even and unshifted dt embeddings both inject. The linear terms on the
actual signed odd coordinate and the dΩ term are treated separately. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped TensorProduct
open Polynomial
variable {k V U : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
set_option maxHeartbeats 640000

omit [CharZero k] in
theorem tensor_inj (g : Polynomial k →ₗ[k] Forms k 1)
    (h : Function.Injective g) (V : Type) [AddCommGroup V] [Module k V] :
    Function.Injective (g.lTensor V) := by
  have kg : LinearMap.ker g = ⊥ := (LinearMap.ker_eq_bot (f:=g)).mpr h
  have split : ∃ s : Forms k 1 →ₗ[k] Polynomial k, s.comp g = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K:=k) (V:=Polynomial k) (V':=Forms k 1) g kg
  obtain ⟨s,hs⟩ := split
  refine Function.LeftInverse.injective (show Function.LeftInverse (s.lTensor V) (g.lTensor V) from ?_)
  intro z
  induction z with
  | zero => rw [map_zero,map_zero]
  | add _ _ a b => rw [map_add,map_add,a,b]
  | tmul v p =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,show s (g p) = p from DFunLike.congr_fun hs p]

omit [CharZero k] in
theorem even_inj (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Function.Injective ((poly k).toLinearMap.lTensor V) := by
  apply tensor_inj
  intro p q h
  have t : read k (poly k p) = read k (poly k q) := congrArg (read k) h
  rw [read_poly,read_poly] at t
  exact TrivSqZeroExt.inl_injective t

omit [CharZero k] in
theorem odd_inj (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Function.Injective ((differential k).lTensor V) := by
  apply tensor_inj
  intro p q h
  have t := congrArg (read k) h
  rw [read_differential,read_differential] at t
  exact TrivSqZeroExt.inr_injective t

theorem unary_even (D : U →ₗ[k] V) (x : U ⊗[k] Polynomial k) :
    D.rTensor (Forms k 1) ((piece k 1 0).subtype.lTensor U
      ((even k).toLinearMap.lTensor U x)) =
      (poly k).toLinearMap.lTensor V (D.rTensor (Polynomial k) x) := by
  induction x with
  | zero => simp
  | add _ _ e f => simp only [map_add,e,f]
  | tmul u p => simp only [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]; rfl

theorem unary_odd (D : U →ₗ[k] V) (x : U ⊗[k] Polynomial k) :
    D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U
      ((odd k).toLinearMap.lTensor U x)) =
      (differential k).lTensor V (-(D.rTensor (Polynomial k) x)) := by
  induction x with
  | zero => simp
  | add _ _ e f => simp only [map_add,neg_add,e,f]
  | tmul u p =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul,map_neg,LinearMap.lTensor_tmul]
    exact TensorProduct.tmul_neg _ _

theorem vertical_even (x : V ⊗[k] Polynomial k) :
    (d k 1).lTensor V ((piece k 1 0).subtype.lTensor V
      ((even k).toLinearMap.lTensor V x)) =
      (differential k).lTensor V (derivative.lTensor V x) := by
  induction x with
  | zero => simp
  | add _ _ e f => simp only [map_add,e,f]
  | tmul v p =>
    simp only [LinearMap.lTensor_tmul]
    exact congrArg (fun z => v ⊗ₜ[k] z) (d_poly p)

#print axioms even_inj
#print axioms odd_inj
#print axioms unary_even
#print axioms unary_odd
#print axioms vertical_even
end HigherReconstruction.HRForms.Line
end

/- HRFormsLineBinary | source dde55e3ebd15d5582e83d1481ba28e0f4fc371c845dda6ec01fa50568eb224f4
Finite quotient bracket identities for both degree-zero polynomial inputs and the two orders of the mixed input on Ω₁. Explicitly transports the minus dt coordinate and proves how symmetry descends to swapped polynomial coefficients. No endpoint equivalence or theorem of Dolgushev–Rogers is assumed or asserted. -/

/-! The two mixed slots of the actual shifted bracket over Ω₁.
`odd` encodes minus dt; reversing this sign would change the evolution
equation. The product q*t is transported in the specified order. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open OddRoof.CompletedInterval
open OddRoof.DiscChart.Weight
open Polynomial
open scoped TensorProduct
variable {k V U W : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W]
set_option maxHeartbeats 480000

omit [CharZero k] in
theorem over_pair (D : V →ₗ[k] U →ₗ[k] W) {e f q : ℤ} (h : e*q=0)
    (a : Polynomial k ≃ₗ[k] ↥(piece k 1 e)) (b : Polynomial k ≃ₗ[k] ↥(piece k 1 f))
    (g : Polynomial k →ₗ[k] Forms k 1)
    (law : ∀ p t, (a p).val * (b t).val = g (p*t))
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    binary 1 q e f D (a.toLinearMap.lTensor V x) (b.toLinearMap.lTensor U y) =
      g.lTensor W (bracket D x y) := by
  induction x with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul v p =>
    induction y with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul u t =>
      rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,binary_pure,h,
        show χ k 0 = 1 by simp [χ],one_smul,bracket_pure,LinearMap.lTensor_tmul]
      exact congrArg (fun z => D v u ⊗ₜ[k] z) (law p t)

theorem pair_even (D : V →ₗ[k] U →ₗ[k] W)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    binary 1 0 0 0 D ((even k).toLinearMap.lTensor V x) ((even k).toLinearMap.lTensor U y) =
      (poly k).toLinearMap.lTensor W (bracket D x y) :=
  over_pair D (q:=0) (by norm_num) (even k) (even k) (poly k).toLinearMap
    (fun p t => (map_mul (poly k) p t).symm) x y

omit [CharZero k] in
theorem neg_pair (D : V →ₗ[k] U →ₗ[k] W)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    (-differential k).lTensor W (bracket D x y) =
      (differential k).lTensor W (-(bracket D x y)) := by
  generalize bracket D x y = z
  induction z with
  | zero => simp
  | add _ _ ha hb => simp only [neg_add,map_add,ha,hb]
  | tmul w p =>
    rw [map_neg,LinearMap.lTensor_tmul,LinearMap.neg_apply,LinearMap.lTensor_tmul,
      TensorProduct.tmul_neg]

theorem pair_right (D : V →ₗ[k] U →ₗ[k] W)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    binary 1 (-1) 0 1 D ((even k).toLinearMap.lTensor V x) ((odd k).toLinearMap.lTensor U y) =
      (differential k).lTensor W (-(bracket D x y)) := by
  refine (over_pair D (q:=-1) (by norm_num) (even k) (odd k) (-differential k) ?_ x y).trans
    (neg_pair D x y)
  intro p t
  have flipSign (a b : Forms k 1) : a*(-b) = -(a*b) := mul_neg a b
  rw [even_apply,odd_apply,LinearMap.neg_apply,differential_at,differential_at,map_mul,
    flipSign,mul_assoc]

theorem pair_left (D : V →ₗ[k] U →ₗ[k] W)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    binary 1 0 1 0 D ((odd k).toLinearMap.lTensor V x) ((even k).toLinearMap.lTensor U y) =
      (differential k).lTensor W (-(bracket D x y)) := by
  refine (over_pair D (q:=0) (by norm_num) (odd k) (even k) (-differential k) ?_ x y).trans
    (neg_pair D x y)
  intro p t
  have flipSign (a b : Forms k 1) : -a*b = -(a*b) := neg_mul a b
  rw [odd_apply,even_apply,LinearMap.neg_apply,differential_at,differential_at,map_mul,
    flipSign,mul_assoc (poly k p) (dt k) (poly k t),dt_poly,← mul_assoc]

omit [CharZero k] in
theorem swapped (D : V →ₗ[k] U →ₗ[k] W) (E : U →ₗ[k] V →ₗ[k] W)
    (law : ∀ v u, E u v = D v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    bracket E y x = bracket D x y := by
  induction x with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul v p =>
    induction y with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | tmul u t => rw [bracket_pure,bracket_pure,law,mul_comm t p]

#print axioms pair_even
#print axioms pair_right
#print axioms pair_left
#print axioms swapped
end HigherReconstruction.HRForms.Line
end
