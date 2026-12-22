import HigherReconstruction.DiagonalKellerLiteralMixedGraphRightTensor21

/-! The left neighbor of the same original mixed graph slot. Its first
tensor input is the actual A-arrow and its second is the P_F element.
The old graph action applies F to the first input before multiplying
in B. The sign keeps the degree of that very A-arrow before the fold. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def literalMixedGraphFollowingLeftTensor21 {a₀ a₁ a₂ : S} {b₀ b : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (v : Walk L a₁ a₂) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    ((L.hom a₀ a₁).X p ⊗[k] (M.hom b (F.obj a₀)).X q) →ₗ[k] (M.hom b₀ (F.obj a₂)).X n :=
  let ℓ := literalMixedGraphWalkSlotLinear21 F f hf v u (p:=p+q) (n:=n) (by omega)
  let m := (M.m (a:=b) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+q=p+q)).comp (F.push a₀ a₁ p)
  twist (v.deg+r+(p-1)) (TensorProduct.lift (m.compr₂ ℓ))

theorem literalMixedGraphFollowingLeftTensor_tmul21 {a₀ a₁ a₂ : S} {b₀ b : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (v : Walk L a₁ a₂)
    (x : (L.hom a₀ a₁).X p) (z : (M.hom b (F.obj a₀)).X q) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    literalMixedGraphFollowingLeftTensor21 F (a₀:=a₀) f hf v u h (x ⊗ₜ[k] z) =
      following f (v.map (left F)) ((left F).push a₀ a₁ p x) (cons z (u.map (right F)))
        (by rw [deg_cons]; exact h) := by
  rw [following_cons,literalMixedGraphWalk_collapseLeft21]
  let ℓ := literalMixedGraphWalkSlotLinear21 F f hf v u (p:=p+q) (n:=n) (by omega)
  let A : ((L.hom a₀ a₁).X p ⊗[k] (M.hom b (F.obj a₀)).X q) →ₗ[k] (M.hom b₀ (F.obj a₂)).X n :=
    TensorProduct.lift
      (((M.m (a:=b) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+q=p+q)).comp (F.push a₀ a₁ p)).compr₂ ℓ)
  have hread : A (x ⊗ₜ[k] z) =
      f (literalMixedGraphWalk21 F v (M.m (rfl : p+q=p+q) (F.push a₀ a₁ p x) z) u)
        (n:=n) (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega) := by
    dsimp only [A]
    rw [TensorProduct.lift.tmul]
    exact literalMixedGraphWalkSlotLinear_val21 F f hf v u (by omega)
      (M.m (rfl : p+q=p+q) (F.push a₀ a₁ p x) z)
  change (twist (v.deg+r+(p-1)) A) (x ⊗ₜ[k] z) = _
  by_cases hp : (v.deg+r+(p-1)) % 2 = 0
  · simp only [twist,if_pos hp]
    exact hread
  · simp only [twist,if_neg hp,LinearMap.neg_apply]
    exact congrArg Neg.neg hread

#print axioms literalMixedGraphFollowingLeftTensor21
#print axioms literalMixedGraphFollowingLeftTensor_tmul21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
