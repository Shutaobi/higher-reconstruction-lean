import HigherReconstruction.GZProject

/-!
# A model-independent Ginzburg dg algebra on the surviving path product
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

open Ordinary
variable [Fintype J]

/-- Γ of a reduced potential, on all surviving path coordinates.
The graded product is completed within each degree. Its ordinary
dg algebra takes the finite-degree span, not the full product of
all degrees. -/
structure Target (U : Series k J) where
  gr : Grading k (Paths q e → k)
  ambient : Ambient gr
  degree : ∀ x n, x ∈ gr.C n ↔ ∀ p, -((gamma q).degMiss e p:ℤ) ≠ n → x p = 0
  one : ∀ p, ambient.unit p = if p.val.arrows=[] then 1 else 0
  product : ∀ x y, ambient.mul x y = Path.prod (gamma q) e x y
  equations : Reduced q e U gr.d

namespace Target
variable {q e} {U : Series k J}

def dg (T : Target q e U) : DG k := T.ambient.dg

theorem grade_eq (T S : Target q e U) : T.gr = S.gr := by
  have hc : T.gr.C = S.gr.C := by
    funext n
    apply Submodule.ext
    intro x
    exact (T.degree x n).trans (S.degree x n).symm
  have hd := T.equations.unique S.equations
  cases T with
  | mk g _ _ _ _ _ =>
    cases S with
    | mk h _ _ _ _ _ =>
      cases g;cases h
      simp only at hc hd
      subst_vars;rfl

theorem unique (T S : Target q e U) : T = S := by
  have he := T.grade_eq S
  have hu : T.ambient.unit = S.ambient.unit :=
    funext fun p => (T.one p).trans (S.one p).symm
  have hm : T.ambient.mul = S.ambient.mul :=
    LinearMap.ext fun x => LinearMap.ext fun y => (T.product x y).trans (S.product x y).symm
  cases T with
  | mk g r _ _ _ _ =>
    cases S with
    | mk h s _ _ _ _ =>
      simp only at he hu hm
      subst h
      cases r;cases s
      simp only at hu hm
      subst_vars;rfl

end Target

variable {q e} {V : Type u} [AddCommGroup V] [Module k V]
    {A : Discrete k V} {D : Pointed A}
    {M : Path.Model (gamma q) e D} {W : Series k J}

def Equations.target (F : Equations q e M W) : Target q e (cut q e W) where
  gr := M.deleted
  ambient := Surviving.deleted M
  degree := M.deleted_grade
  one := by
    intro p
    apply (M.deleted_one p).trans
    by_cases h : p.val.arrows = [] <;> simp [h]
  product := fun _ _ => rfl
  equations := F.projected

set_option maxHeartbeats 1000000 in
theorem Equations.isGinzburg (F : Equations q e M W) (S : Target q e (cut q e W)) :
    (Surviving.deleted M).dg = S.dg := by
  change F.target.dg = S.dg
  exact congrArg Target.dg (F.target.unique S)

#print axioms Target.unique
#print axioms Equations.target
#print axioms Equations.isGinzburg
end HigherReconstruction.PCDual.GZ
