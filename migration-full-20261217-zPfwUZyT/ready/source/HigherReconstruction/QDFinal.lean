import HigherReconstruction.QDTarget
import HigherReconstruction.QDAtVertex

/-!
# §6.3, lem:completed-deletion

Here is the actual product comparison for the completed h-adjoined
complex of §6.2. Only the original graded path coordinates are input.
The alternative proof uses the bounded h-count in each homogeneous
degree instead of an infinite perturbation series.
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


open HigherReconstruction.PCTensor

def fromProduct (T : AlgebraData A) (b : Module.Basis q.Path k V)
    (degree : ∀ p, b p ∈ A.C (-(wordDegree q p.arrows:ℤ)))
    (vertex : ∀ p, T.e (b p) = if p.start=e ∧ p.arrows=[] then 1 else 0)
    (product : ∀ x y p, T.μ.f (pairing x y) (b p) =
      CompletedPathProduct.mul q (fun v s => x (atPath q b v s))
        (fun v s => y (atPath q b v s)) p.start p.arrows) :
    Model q e T.pointed where
  b := b
  degree := degree
  vertex := vertex
  split := by
    intro p
    apply pair_ext
    intro x y
    change T.pointed.mul x y (b p) = _
    rw [T.mul_eq,product,CompletedPathProduct.mul,map_cuts]
    apply sumCuts_congr
    intro l r _
    rw [pairing_apply]

namespace Model
variable {q e} (M : Model q e D)

theorem h_zero : M.project.f D.h = 0 := M.positive 0 D.hWord

theorem completed_deletion :
    QuasiIso M.project ∧ Function.Surjective M.project.f ∧
    M.project.f D.h = 0 ∧ M.project.f D.eWord = 0 ∧
    (∀ x p, M.project.f x p = x 0 (M.b p.val)) ∧
    (∀ x y, M.project.f (D.products.prod x y) = prod q e (M.project.f x) (M.project.f y)) ∧
    (∀ g p, M.deleted.d g p = M.extend g (A.d (M.b p.val))) :=
  ⟨M.project_quasi,M.project_onto,M.h_zero,M.vertex_zero,M.project_coeff,M.project_mul,
   M.differential_apply⟩

theorem relations :
    D.h ∈ D.bar.C (-1) ∧ D.bar.d D.h = D.eWord ∧
    D.products.prod D.eWord D.h = D.h ∧ D.products.prod D.h D.eWord = D.h ∧
    D.products.prod D.eWord D.eWord = D.eWord :=
  ⟨D.h_grade,D.dh,D.eh,D.he,D.vertex_mul⟩

#print axioms fromProduct
#print axioms completed_deletion
#print axioms relations
end Model
end HigherReconstruction.PCDual.Path
