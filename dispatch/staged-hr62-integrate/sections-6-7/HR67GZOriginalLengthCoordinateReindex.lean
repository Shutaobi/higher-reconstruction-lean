import HigherReconstruction.GZLiteralContinuity

/-! Reindex the full original path-coefficient product by word length.
This is the length of every letter in the path, not its cohomological
degree. Both directions retain the same path and its endpoint labels. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Literal
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def originalLengthCoordinates :
    (q.Path → k) ≃ₗ[k] (∀ n : ℕ, {p : q.Path // p.arrows.length = n} → k) where
  toFun x n p := x p.val
  invFun y p := y p.arrows.length ⟨p, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext n p
    obtain ⟨p, hp⟩ := p
    subst n
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalLengthCoordinates_eval
    (x : q.Path → k) (n : ℕ) (p : {p : q.Path // p.arrows.length = n}) :
    originalLengthCoordinates q x n p = x p.val := rfl

theorem originalLengthCoordinates_inverse_eval
    (y : ∀ n : ℕ, {p : q.Path // p.arrows.length = n} → k) (p : q.Path) :
    (originalLengthCoordinates q).symm y p = y p.arrows.length ⟨p, rfl⟩ := rfl

/-- The point topology on those same coefficients after reindexing. -/
def originalLengthCoordinateTopology :
    TopologicalSpace (∀ n : ℕ, {p : q.Path // p.arrows.length = n} → k) :=
  pointTopology (fun x (p : Σ n : ℕ, {p : q.Path // p.arrows.length = n}) => x p.1 p.2)

theorem originalLengthCoordinates_continuous :
    @Continuous _ _ (productTopology (k:=k) (q:=q))
      (originalLengthCoordinateTopology (k:=k) q) (originalLengthCoordinates q) := by
  apply continuous_point
  intro p
  exact point_continuous (fun x : q.Path → k => fun t : q.Path => x t) p.2.val

theorem originalLengthCoordinates_inverse_continuous :
    @Continuous _ _ (originalLengthCoordinateTopology (k:=k) q)
      (productTopology (k:=k) (q:=q)) (originalLengthCoordinates (k:=k) q).symm := by
  apply continuous_point
  intro p
  exact point_continuous (fun x : ∀ n : ℕ, {p : q.Path // p.arrows.length = n} → k =>
    fun t : Σ n : ℕ, {p : q.Path // p.arrows.length = n} => x t.1 t.2)
      ⟨p.arrows.length, ⟨p, rfl⟩⟩

#print axioms originalLengthCoordinates_inverse_eval
#print axioms originalLengthCoordinates_continuous
#print axioms originalLengthCoordinates_inverse_continuous
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
