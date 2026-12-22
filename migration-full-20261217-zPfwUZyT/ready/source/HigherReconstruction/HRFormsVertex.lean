import HigherReconstruction.HRFormsGrade

/-! Literal Ω₀ and the vertex evaluations of the quotient presentation.
Both are compatible with arbitrary simplicial operators. -/
noncomputable section
namespace HigherReconstruction.HRForms
open Finset
variable {k : Type} [Field k] {n m : ℕ}
set_option maxHeartbeats 700000

def vertexValues (k : Type) [Field k] (u : Fin (n+1)) (i : Fin (n+1)) (b : Bool) : k :=
  if b then 0 else if u=i then 1 else 0

theorem vertex_ok (k : Type) [Field k] (u : Fin (n+1)) :
    Admissible (vertexValues k u) where
  tt i j := mul_comm _ _
  td i j := mul_comm _ _
  dd _ _ := by simp [vertexValues]
  sumT := by simp [vertexValues]
  sumD := by simp [vertexValues]

def atVertex (k : Type) [Field k] (u : Fin (n+1)) : Forms k n →ₐ[k] k :=
  descend (vertexValues k u) (vertex_ok k u)

@[simp] theorem vertex_x (k : Type) [Field k] (u i : Fin (n+1)) (b : Bool) :
    atVertex k u (x k i b) = vertexValues k u i b := descend_x _ _ _ _

theorem vertex_pull (k : Type) [Field k] (θ : Fin (m+1) → Fin (n+1)) (u : Fin (m+1)) :
    (atVertex k u).comp (pull k θ) = atVertex k (θ u) := by
  apply alg_ext
  intro i b
  rw [AlgHom.comp_apply,pull_x,fiber,← sum_filter,map_sum]
  cases b <;> simp [vertexValues]

theorem point_time (k : Type) [Field k] (i : Fin 1) : x k i false = 1 := by
  rw [Subsingleton.elim i 0]
  simpa using sumT k 0

theorem point_form (k : Type) [Field k] (i : Fin 1) : x k i true = 0 := by
  rw [Subsingleton.elim i 0]
  simpa using sumD k 0

def point (k : Type) [Field k] : Forms k 0 ≃ₐ[k] k :=
  AlgEquiv.ofBijective (atVertex k (n:=0) 0) (by
    have inv : (Algebra.ofId k (Forms k 0)).comp (atVertex k (n:=0) 0) = AlgHom.id k _ := by
      apply alg_ext
      intro i b
      cases b
      · rw [point_time,map_one,map_one]
      · rw [point_form,map_zero,map_zero]
    constructor
    · intro x y h
      have t := congrArg (Algebra.ofId k (Forms k 0)) h
      change ((Algebra.ofId k (Forms k 0)).comp (atVertex k (n:=0) 0)) x =
        ((Algebra.ofId k (Forms k 0)).comp (atVertex k (n:=0) 0)) y at t
      rwa [inv] at t
    · intro c
      exact ⟨algebraMap k _ c, (atVertex k (n:=0) 0).commutes c⟩)

theorem point_d (z : Forms k 0) : d k 0 z = 0 := by
  have t : algebraMap k (Forms k 0) (point k z) = z := by
    apply (point k).injective
    rw [AlgEquiv.commutes]; rfl
  exact (congrArg (d k 0) t.symm).trans (d_c _)

theorem point_pull (u : Fin (n+1)) (z : Forms k n) :
    point k (pull k (fun _ : Fin 1 => u) z) = atVertex k u z :=
  DFunLike.congr_fun (vertex_pull k (fun _ : Fin 1 => u) 0) z

theorem Hom.vertex {a : Forms k n} {e : ℤ} (h : Hom e a) (he : e ≠ 0) (u : Fin (n+1)) :
    atVertex k u a = 0 := by
  induction h with
  | zero => rw [map_zero]
  | scalar | time => contradiction
  | form i => simp [vertexValues]
  | plus _ _ ih₁ ih₂ => rw [map_add,ih₁ he,ih₂ he,add_zero]
  | @times p q x y _ _ ih₁ ih₂ =>
    rw [map_mul]
    by_cases hp : p=0
    · rw [ih₂ (by omega),mul_zero]
    · rw [ih₁ hp,zero_mul]

#print axioms vertex_pull
#print axioms point
#print axioms point_d
#print axioms point_pull
#print axioms Hom.vertex
end HigherReconstruction.HRForms
end
