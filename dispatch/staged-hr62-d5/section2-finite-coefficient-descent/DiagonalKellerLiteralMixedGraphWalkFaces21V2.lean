import HigherReconstruction.DiagonalWalkFaces
import HigherReconstruction.DiagonalGraphTable

/-! The literal one-mixed-letter stratum of the original graph Walk.
Both pure prefixes are the existing walks mapped along the actual
graph inclusions. The three checked formulas read the terms touching
the one P_F letter from the real Hochschild differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def literalMixedGraphWalk21 {a a₁ : S} {b₀ b : T} {p : ℤ}
    (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b) :
    Walk (glue F) (Sum.inr b₀) (Sum.inl a₁) :=
  (v.map (left F)).append (cons (L:=glue F) z (u.map (right F)))

theorem literalMixedGraphWalk_degree21 {a a₁ : S} {b₀ b : T} {p : ℤ}
    (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b) :
    (literalMixedGraphWalk21 F v z u).deg = v.deg + (p-1+u.deg) := by
  rw [literalMixedGraphWalk21,deg_append,deg_cons,deg_map,deg_map]

theorem literalMixedGraphWalk_inside21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r+1=n) :
    inside f (v.map (left F)) z (u.map (right F)) h =
      -twist (v.deg+r) (f (literalMixedGraphWalk21 F v ((M.hom b (F.obj a)).d p z) u)
        (n:=n) (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega)) := by
  unfold Table.Walk.inside Table.Walk.Slot literalMixedGraphWalk21
  simp only [Table.Walk.deg_map] <;> rfl

theorem literalMixedGraphWalk_collapseLeft21 {a₀ a₁ a₂ : S} {b₀ b : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a₁ a₂)
    (x : (L.hom a₀ a₁).X p) (z : (M.hom b (F.obj a₀)).X q) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    collapse f (v.map (left F)) ((left F).push a₀ a₁ p x) z (u.map (right F)) h =
      twist (v.deg+r+(p-1))
        (f (literalMixedGraphWalk21 F v (M.m (rfl : p+q=p+q) (F.push a₀ a₁ p x) z) u)
          (n:=n) (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega)) := by
  unfold Table.Walk.collapse Table.Walk.Slot literalMixedGraphWalk21
  simp only [Table.Walk.deg_map] <;> rfl

theorem literalMixedGraphWalk_collapseRight21 {a a₁ : S} {b₀ b₁ b₂ : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b₂ (F.obj a)).X p) (y : (M.hom b₁ b₂).X q) (u : Walk M b₀ b₁)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    collapse f (v.map (left F)) z ((right F).push b₁ b₂ q y) (u.map (right F)) h =
      twist (v.deg+r+(p-1))
        (f (literalMixedGraphWalk21 F v (M.m (rfl : p+q=p+q) z y) u)
          (n:=n) (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega)) := by
  unfold Table.Walk.collapse Table.Walk.Slot literalMixedGraphWalk21
  simp only [Table.Walk.deg_map] <;> rfl

#print axioms literalMixedGraphWalk21
#print axioms literalMixedGraphWalk_degree21
#print axioms literalMixedGraphWalk_inside21
#print axioms literalMixedGraphWalk_collapseLeft21
#print axioms literalMixedGraphWalk_collapseRight21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
