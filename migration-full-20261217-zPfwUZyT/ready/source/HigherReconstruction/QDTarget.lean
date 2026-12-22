import HigherReconstruction.QDProduct

/-!
# The target differential graded product and its exact degree convention

On avoiding paths the surviving coefficients in degree n are
arbitrary families supported at minus the sum of the arrow weights.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)

namespace Model
variable {q e} (M : Model q e D)

open HigherReconstruction.PCTensor

theorem path_grade (x : Dual k V) (n : ℤ) :
    x ∈ A.pc.C n ↔ ∀ p : q.Path, -(wordDegree q p.arrows:ℤ) ≠ n → x (M.b p) = 0 := by
  constructor
  · exact fun h p hp => h _ hp _ (M.degree p)
  · intro h
    have he : x = transpose (A.proj n) x := by
      apply M.b.ext; intro p
      rw [transpose_apply]
      by_cases hp : -(wordDegree q p.arrows:ℤ) = n
      · rw [A.proj_same (hp ▸ M.degree p : M.b p ∈ A.C n)]
      · rw [A.proj_ne (M.degree p) hp,map_zero,h p hp]
    exact he.symm ▸ A.restrict_mem n x

theorem deleted_grade (x : q.Miss e → k) (n : ℤ) :
    x ∈ M.deleted.C n ↔ ∀ p, -(q.degMiss e p:ℤ) ≠ n → x p = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩ p hp
    exact (M.path_grade f n).mp hf p.val hp
  · intro h
    refine ⟨M.extend x,(M.path_grade _ n).mpr ?_,M.select_extend x⟩
    intro p hp
    rw [M.extend_apply]
    split
    · rfl
    · exact h _ hp

theorem deleted_prod {x y : q.Miss e → k} {n m : ℤ}
    (hx : x ∈ M.deleted.C n) (hy : y ∈ M.deleted.C m) :
    prod q e x y ∈ M.deleted.C (n+m) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨D.mul f g,D.p.mul_grade hf hg,M.select_mul _ _⟩

theorem leibniz {x : q.Miss e → k} {n : ℤ} (hx : x ∈ M.deleted.C n)
    (y : q.Miss e → k) :
    M.differential (prod q e x y) =
    prod q e (M.differential x) y + Discrete.parity k n • prod q e x (M.differential y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,rfl⟩ : ∃ g, M.select g = y := ⟨_,M.select_extend y⟩
  have hd : A.pc.d (D.mul f g) =
      D.mul (A.pc.d f) g + Discrete.parity k n • D.mul f (A.pc.d g) := by
    rw [Pointed.mul,D.p.mul_diff,pc_sign hf,Arrow.mul_smul_left]
  rw [←M.select_mul,M.differential_select,hd,map_add,map_smul,M.select_mul,M.select_mul,
    M.differential_select,M.differential_select]

theorem kernel (x : D.corners.pieces.Total) :
    M.project.f x = 0 ↔ ∀ p, ¬q.Visits e p → x 0 (M.b p) = 0 := by
  constructor
  · intro h p hp
    exact (M.project_coeff x ⟨p,hp⟩).symm.trans (congrFun h ⟨p,hp⟩)
  · intro h;funext p
    exact (M.project_coeff x p).trans (h p.val p.property)

theorem positive (n : ℕ) (x : D.corners.pieces.At (n+1)) :
    M.project.f (Pieces.Products.put (n+1) x) = 0 := by
  rw [M.project_apply,Pieces.Products.put_other _ _ (by omega),map_zero]

theorem vertex_zero : M.project.f (Pieces.Products.put 0 D.e) = 0 := by
  apply (M.kernel _).mpr
  intro p hp
  rw [Pieces.Products.put_apply]
  change D.e (M.b p) = 0
  rw [M.vertex,if_neg (fun h => hp (Or.inl h.1))]

#print axioms deleted_grade
#print axioms leibniz
#print axioms kernel
#print axioms vertex_zero
end Model
end HigherReconstruction.PCDual.Path
