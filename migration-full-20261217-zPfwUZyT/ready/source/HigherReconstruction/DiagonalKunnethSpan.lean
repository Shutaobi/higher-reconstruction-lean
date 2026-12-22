import HigherReconstruction.DiagonalKunnethHomotopy
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The span of representatives modulo boundaries, without degreewise finiteness -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}

variable {C D : Cochain.{u,v} k} {J K : ℤ → Type}
variable (x : ListOf C J) (y : ListOf D K)


def cover (n : ℤ) : Submodule k (C.X (n+1)) :=
  Submodule.span k (Set.range (x.term (n+1))) ⊔ LinearMap.range (C.d n)

theorem mem_cover_term (n : ℤ) (i : J (n+1)) : x.term (n+1) i ∈ cover x n :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩)

theorem mem_cover_diff (n : ℤ) (z : C.X n) : C.d n z ∈ cover x n :=
  Submodule.mem_sup_right ⟨z,rfl⟩

theorem spans_of_cover
    (h : ∀ n z, C.d (n+1) z = 0 → z ∈ cover x n) : x.Spans := by
  intro n z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h n z hz)
  obtain ⟨u,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u.support,u,v,rfl⟩

theorem leftDiff (i : Place n) (a : C.X i.p) (c : D.X i.q) (hc : D.d i.q c = 0) :
    pure C D i.l (C.d i.p a) c ∈ cover (product x y) n := by
  have h := mem_cover_diff (product x y) n (pure C D i a c)
  change diff C D n (pure C D i a c) ∈ _ at h
  rw [diff_pure,hc,map_zero] at h
  simpa [twist] using h

theorem rightDiff (i : Place n) (a : C.X i.p) (c : D.X i.q) (ha : C.d i.p a = 0) :
    pure C D i.r a (D.d i.q c) ∈ cover (product x y) n := by
  have h := mem_cover_diff (product x y) n (twist i.p (pure C D i a c))
  change diff C D n (twist i.p (pure C D i a c)) ∈ _ at h
  rw [twist_map,diff_pure,ha,map_zero,LinearMap.zero_apply,zero_add] at h
  unfold twist at h
  split at h <;> simpa using h

#print axioms spans_of_cover
#print axioms leftDiff
#print axioms rightDiff
end
end HigherReconstruction.DiagonalTensor
