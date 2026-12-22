
import HigherReconstruction.GZSandwichBridge
import HigherReconstruction.GZSandwichReverse
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open CompletedPathProduct (wordDegree)
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

structure GradientSplit (p : (gamma q).Path) where
  left : List (Letter I J)
  a : J
  right : List (Letter I J)
  decomp : p.arrows = left ++ (reverse a :: right)
  leftZero : wordDegree (gamma q) left = 0
  rightZero : wordDegree (gamma q) right = 0

def gradientSplit (p : PathDegree (gamma q) (-1)) : GradientSplit p.val :=
  let h : wordDegree (gamma q) p.val.arrows = 1 := by
    have e := p.property
    change -(wordDegree (gamma q) p.val.arrows : ℤ) = -1 at e
    omega
  Classical.choice (by
    obtain ⟨l,a,r,e,hl,hr⟩ := one_reverse (q:=q) p.val.arrows h
    exact ⟨⟨l,a,r,e,hl,hr⟩⟩)

def gradientSandwich (W : Moser.Series k J) (p : PathDegree (gamma q) (-1)) : (gamma q).Path → k :=
  let b := gradientSplit p
  prod (atom p.val.start b.left) (prod (gradient q W b.a) (atom (q.src b.a) b.right))

theorem boundary_gradient (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (p : PathDegree (gamma q) (-1)) :
    E.d (atom p.val.start p.val.arrows) = gradientSandwich W p := by
  let b := gradientSplit p
  change _ = prod (atom p.val.start b.left) (prod (gradient q W b.a) (atom (q.src b.a) b.right))
  have hc := p.val.valid
  rw [b.decomp] at hc ⊢
  exact path_gradient W E rev p.val.start b.left b.a b.right hc b.leftZero b.rightZero

theorem gamma_boundary_column (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (p : PathDegree (gamma q) (-1)) (z : PathDegree (gamma q) ((-1:ℤ)+1)) :
    differentialDegreeRows E (-1) z p = gradientSandwich W p z.val := by
  change differentialRows E z.val p.val = _
  rw [differentialRows,toTest_apply_test,← atom_path,boundary_gradient W E rev]

theorem gamma_boundary_finite (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (x : PathDegree (gamma q) (-1) →₀ k) :
    RowFinite.act (differentialDegreeRows E (-1)) x =
      ∑ p ∈ x.support, x p • (fun z : PathDegree (gamma q) ((-1:ℤ)+1) => gradientSandwich W p z.val) := by
  funext z
  rw [act_finite_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  change x p * differentialDegreeRows E (-1) z p = x p * gradientSandwich W p z.val
  rw [gamma_boundary_column W E rev]

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

theorem gamma_boundary_closure (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p) :
    Set.range (fun x : PathDegree (gamma q) (-1) → k => fun z : PathDegree (gamma q) ((-1:ℤ)+1) =>
      E.d (extendDegree (degree I (Letter I J) (gamma q)) (-1) x) z.val) =
    closure (Set.range (fun x : PathDegree (gamma q) (-1) →₀ k =>
      ∑ p ∈ x.support, x p • (fun z : PathDegree (gamma q) ((-1:ℤ)+1) => gradientSandwich W p z.val))) := by
  rw [← diff_degree_image E (-1)]
  simpa only [← gamma_boundary_finite W E rev] using (row_image_closure (differentialDegreeRows E (-1))).symm

#print axioms gamma_boundary_column
#print axioms gamma_boundary_closure
end HigherReconstruction.PCDual.GZ.Literal

