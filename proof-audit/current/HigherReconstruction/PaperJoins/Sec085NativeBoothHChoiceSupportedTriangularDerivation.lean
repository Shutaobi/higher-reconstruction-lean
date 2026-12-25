import HigherReconstruction.PeifferWindowAdjoin
import HigherReconstruction.PeifferAdjoin

/-! Exact independence of the normalized h choice in the freely
supported derived quotient. This first module constructs the twisted
derivation on the actual relation quotient, not on formal words alone.
Uses the same upper-triangular construction as X.d itself. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide HAdjoin
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
variable (X : HAdjoin.Data k Λ) (Y : AlgebraDG k)
variable (F G : StrictDG (full X).W (full X).d Y.W Y.d)
variable (same : ∀ a : Λ, F.alg (X.i a) = G.alg (X.i a))
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

local notation "E₀" => F.alg (X.i X.e)
local notation "h₁" => F.alg X.hc
local notation "h₂" => G.alg X.hc

def nativeBoothHPrimitive85 : Y.T := h₁ * (h₁-h₂)

private theorem nativeBoothHL₁85 : E₀*h₁=h₁ := by
  rw [← map_mul, X.eh]
private theorem nativeBoothHR₁85 : h₁*E₀=h₁ := by
  rw [← map_mul, X.he]
include same in
private theorem nativeBoothHL₂85 : E₀*h₂=h₂ := by
  rw [same, ← map_mul, X.eh]
include same in
private theorem nativeBoothHR₂85 : h₂*E₀=h₂ := by
  rw [same, ← map_mul, X.he]

theorem nativeBoothHPrimitive_grade85 : nativeBoothHPrimitive85 X Y F G ∈ Y.W (-2) := by
  have hh : X.hc ∈ (full X).W (-1) := by
    change X.hc ∈ X.signedPiece (-1)
    rw [X.signed_nonpos (by decide : (-1:ℤ)≤0)]
    exact X.h_mem
  exact Y.valid.product (F.grade hh) ((Y.W (-1)).sub_mem (F.grade hh) (G.grade hh))

include same in
theorem nativeBoothHPrimitive_d85 : Y.d (nativeBoothHPrimitive85 X Y F G) = h₁-h₂ := by
  have hh : X.hc ∈ (full X).W (-1) := by
    change X.hc ∈ X.signedPiece (-1)
    rw [X.signed_nonpos (by decide : (-1:ℤ)≤0)]
    exact X.h_mem
  have d₁ : Y.d h₁ = E₀ := by rw [← F.chain]; exact congrArg F.alg X.d_h
  have d₂ : Y.d h₂ = E₀ := by
    rw [← G.chain]
    change G.alg (X.d X.hc) = E₀
    rw [X.d_h, same]
  unfold nativeBoothHPrimitive85
  rw [Y.valid.leibniz (F.grade hh), d₁, map_sub, d₁, d₂, sub_self, mul_zero, smul_zero, add_zero,
    mul_sub, nativeBoothHL₁85 X Y F, nativeBoothHL₂85 X Y F G same]

private theorem nativeBoothHPrimitive_left85 :
    E₀ * nativeBoothHPrimitive85 X Y F G = nativeBoothHPrimitive85 X Y F G := by
  unfold nativeBoothHPrimitive85
  rw [← mul_assoc, nativeBoothHL₁85 X Y F]

include same in
private theorem nativeBoothHPrimitive_right85 :
    nativeBoothHPrimitive85 X Y F G * E₀ = nativeBoothHPrimitive85 X Y F G := by
  unfold nativeBoothHPrimitive85
  rw [mul_assoc, sub_mul, nativeBoothHR₁85 X Y F, nativeBoothHR₂85 X Y F G same]

local notation "b" => nativeBoothHPrimitive85 X Y F G

private def nativeBoothHTriCoeff85 : Λ →ₐ[k] Module.End k (Y.T × Y.T) :=
  (Triangular.diag (k:=k)).comp (F.alg.comp X.i)

include same in
private theorem nativeBoothHTriLeft85 :
    nativeBoothHTriCoeff85 X Y F X.e * Triangular.endomorphism (-h₁) b h₂ =
      Triangular.endomorphism (-h₁) b h₂ := by
  change Triangular.diag E₀ * Triangular.endomorphism (-h₁) b h₂ = _
  rw [Triangular.diag_eq, Triangular.mul, mul_neg, nativeBoothHL₁85 X Y F,
    zero_mul, add_zero, nativeBoothHPrimitive_left85 X Y F G,
    nativeBoothHL₂85 X Y F G same]

include same in
private theorem nativeBoothHTriRight85 :
    Triangular.endomorphism (-h₁) b h₂ * nativeBoothHTriCoeff85 X Y F X.e =
      Triangular.endomorphism (-h₁) b h₂ := by
  change Triangular.endomorphism (-h₁) b h₂ * Triangular.diag E₀ = _
  rw [Triangular.diag_eq, Triangular.mul, neg_mul, nativeBoothHR₁85 X Y F, mul_zero,
    zero_add, nativeBoothHPrimitive_right85 X Y F G same, nativeBoothHR₂85 X Y F G same]

include same in
def nativeBoothHTri85 : X.Q →ₐ[k] Module.End k (Y.T × Y.T) :=
  X.eval (nativeBoothHTriCoeff85 X Y F) (Triangular.endomorphism (-h₁) b h₂)
    (nativeBoothHTriLeft85 X Y F G same) (nativeBoothHTriRight85 X Y F G same)

local notation "Tₕ" => nativeBoothHTri85 X Y F G same

theorem nativeBoothHTri_i85 (a : Λ) :
    Tₕ (X.i a) = Triangular.endomorphism (F.alg (X.i a)) 0 (G.alg (X.i a)) := by
  have h : Tₕ (X.i a) = nativeBoothHTriCoeff85 X Y F a :=
    X.eval_i _ _ (nativeBoothHTriLeft85 X Y F G same)
      (nativeBoothHTriRight85 X Y F G same) a
  rw [h]
  change Triangular.diag (F.alg (X.i a)) = _
  rw [Triangular.diag_eq, same a]

theorem nativeBoothHTri_h85 :
    Tₕ X.hc = Triangular.endomorphism (-h₁) b h₂ :=
  X.eval_hc _ _ (nativeBoothHTriLeft85 X Y F G same) (nativeBoothHTriRight85 X Y F G same)

/-- Linear map obtained from the off-diagonal entry. Defined on the
actual quotient Q because the supported generator relations hold. -/
def nativeBoothHOperator85 : X.Q →ₗ[k] Y.T :=
  (LinearMap.fst k Y.T Y.T).comp
    ((LinearMap.applyₗ ((0:Y.T),(1:Y.T))).comp (nativeBoothHTri85 X Y F G same).toLinearMap)

local notation "H" => nativeBoothHOperator85 X Y F G same

theorem nativeBoothH_at85 (q : X.Q) : H q = (Tₕ q (0,1)).1 := rfl

theorem nativeBoothH_triShape85 (q : X.Q) :
    Tₕ q = Triangular.endomorphism (F.alg (X.sign q)) (H q) (G.alg q) := by
  have ht : ∃ z : Y.T, Tₕ q = Triangular.endomorphism (F.alg (X.sign q)) z (G.alg q) := by
    refine X.induction (P := fun t => ∃ z : Y.T, Tₕ t =
      Triangular.endomorphism (F.alg (X.sign t)) z (G.alg t)) ?_ ?_ ?_ ?_ ?_ q
    · intro r
      rw [← X.i.commutes, nativeBoothHTri_i85 X Y F G same, X.sign_i]
      exact ⟨0,rfl⟩
    · intro a
      rw [nativeBoothHTri_i85 X Y F G same, X.sign_i]
      exact ⟨0,rfl⟩
    · exact ⟨b,(nativeBoothHTri_h85 X Y F G same).trans (by rw [X.sign_h,map_neg])⟩
    · rintro p q ⟨c,hc⟩ ⟨z,hz⟩
      rw [map_add,hc,hz,Triangular.add,map_add X.sign,map_add F.alg,map_add G.alg]
      exact ⟨c+z,rfl⟩
    · rintro p q ⟨c,hc⟩ ⟨z,hz⟩
      rw [map_mul,hc,hz,Triangular.mul,map_mul X.sign,map_mul F.alg,map_mul G.alg]
      exact ⟨F.alg (X.sign p)*z+c*G.alg q,rfl⟩
  obtain ⟨z,hz⟩ := ht
  have h : H q=z := by rw [nativeBoothH_at85 X Y F G same,hz,Triangular.ext_bottom]
  rw [h,hz]

theorem nativeBoothH_i85 (a : Λ) : H (X.i a) = 0 := by
  rw [nativeBoothH_at85 X Y F G same,nativeBoothHTri_i85 X Y F G same,Triangular.ext_bottom]

theorem nativeBoothH_h85 : H X.hc = b := by
  rw [nativeBoothH_at85 X Y F G same,nativeBoothHTri_h85 X Y F G same,Triangular.ext_bottom]

/-- Crucial sign: parity is the *source* sign X.sign in the first
term; it is not a map assumed on the arbitrary target Y. -/
theorem nativeBoothH_leibniz85 (p q : X.Q) :
    H (p*q) = F.alg (X.sign p) * H q + H p * G.alg q := by
  rw [nativeBoothH_at85 X Y F G same, map_mul, nativeBoothH_triShape85 X Y F G same p,
    nativeBoothH_triShape85 X Y F G same q, Triangular.mul, Triangular.ext_bottom]

#print axioms nativeBoothHPrimitive_d85
#print axioms nativeBoothH_triShape85
#print axioms nativeBoothH_leibniz85
end HigherReconstruction.PeifferBar.Adjoined
end
