import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21
import HigherReconstruction.DiagonalWalkRecursion
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! One actual multilinear linearization step for the mixed-word bar
calculation: the two input letters are the original P_F slot and the
first B letter on its right. The existing multilinearity in the
resulting P_F slot, applied to the actual B multiplication, makes
this signed following face a map out of their genuine tensor product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def literalMixedGraphWalkSlotLinear21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (v : Walk L a a₁) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r=n) :
    (M.hom b (F.obj a)).X p →ₗ[k] (M.hom b₀ (F.obj a₁)).X n :=
  Classical.choose (hf (p:=p) (n:=n) (v.map (left F)) (u.map (right F)) h)

theorem literalMixedGraphWalkSlotLinear_val21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (v : Walk L a a₁) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r=n)
    (z : (M.hom b (F.obj a)).X p) :
    literalMixedGraphWalkSlotLinear21 F f hf v u h z =
      f (literalMixedGraphWalk21 F v z u) (n:=n)
        (by rw [literalMixedGraphWalk21,deg_append,deg_cons]; exact h) :=
  ((Classical.choose_spec (hf (p:=p) (n:=n) (v.map (left F)) (u.map (right F)) h)) z).symm

def literalMixedGraphFollowingTensor21 {a a₁ : S} {b₀ b₁ b₂ : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (v : Walk L a a₁) (u : Walk M b₀ b₁)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    ((M.hom b₂ (F.obj a)).X p ⊗[k] (M.hom b₁ b₂).X q) →ₗ[k] (M.hom b₀ (F.obj a₁)).X n :=
  let ℓ := literalMixedGraphWalkSlotLinear21 F f hf v u (p:=p+q) (n:=n) (by omega)
  twist (v.deg+r+(p-1)) (TensorProduct.lift
    ((M.m (a:=b₁) (b:=b₂) (c:=F.obj a) (rfl : p+q=p+q)).compr₂ ℓ))

theorem literalMixedGraphFollowingTensor_tmul21 {a a₁ : S} {b₀ b₁ b₂ : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (v : Walk L a a₁)
    (z : (M.hom b₂ (F.obj a)).X p) (y : (M.hom b₁ b₂).X q) (u : Walk M b₀ b₁)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    literalMixedGraphFollowingTensor21 F (b₂:=b₂) f hf v u h (z ⊗ₜ[k] y) =
      following f (v.map (left F)) z (cons ((right F).push b₁ b₂ q y) (u.map (right F)))
        (by rw [deg_cons]; exact h) := by
  rw [following_cons,literalMixedGraphWalk_collapseRight21]
  let ℓ := literalMixedGraphWalkSlotLinear21 F f hf v u (p:=p+q) (n:=n) (by omega)
  let A : ((M.hom b₂ (F.obj a)).X p ⊗[k] (M.hom b₁ b₂).X q) →ₗ[k] (M.hom b₀ (F.obj a₁)).X n :=
    TensorProduct.lift ((M.m (a:=b₁) (b:=b₂) (c:=F.obj a) (rfl : p+q=p+q)).compr₂ ℓ)
  have hread : A (z ⊗ₜ[k] y) =
      f (literalMixedGraphWalk21 F v (M.m (rfl : p+q=p+q) z y) u)
        (n:=n) (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega) := by
    dsimp only [A]
    rw [TensorProduct.lift.tmul]
    exact literalMixedGraphWalkSlotLinear_val21 F f hf v u (by omega) (M.m (rfl : p+q=p+q) z y)
  change (twist (v.deg+r+(p-1)) A) (z ⊗ₜ[k] y) = _
  by_cases hp : (v.deg+r+(p-1)) % 2 = 0
  · simp only [twist,if_pos hp]
    exact hread
  · simp only [twist,if_neg hp,LinearMap.neg_apply]
    exact congrArg Neg.neg hread

#print axioms literalMixedGraphWalkSlotLinear_val21
#print axioms literalMixedGraphFollowingTensor21
#print axioms literalMixedGraphFollowingTensor_tmul21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
