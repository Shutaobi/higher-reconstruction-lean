
import HigherReconstruction.GZSandwichApplication
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal.Loop
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero)
open scoped Classical BigOperators
universe u
variable {k : Type u} [Field k]
abbrev A := ULift.{u} Bool
def xx : A.{u} := ⟨false⟩
def yy : A.{u} := ⟨true⟩

def q : GradedQuiver PUnit.{u+1} A.{u} := ⟨fun _ => PUnit.unit,fun _ => PUnit.unit,fun _ => 0⟩

theorem all_composable (s : List A.{u}) : q.Composable PUnit.unit s := by
  induction s with
  | nil => trivial
  | cons a s h => exact ⟨rfl,h⟩

def path (s : List A.{u}) : q.Path := ⟨PUnit.unit,s,all_composable s⟩

/-- The only nonzero cyclic derivative in the two-loop test is x². Label the
other (zero) derivative by y. The chosen primitive is W=x³/3 when 3 is invertible. -/
def relation (i : A.{u}) : q.Path → k :=
  if i.down then 0 else atom PUnit.unit [xx,xx]

theorem no_x_subword (n : ℕ) (l m r : List A.{u})
    (h : l ++ (m ++ r) = List.replicate n yy) : m ≠ [xx,xx] := by
  intro e
  have hx : xx ∈ l ++ (m ++ r) := by simp [e]
  rw [h] at hx
  exact Bool.noConfusion (congrArg ULift.down (List.eq_of_mem_replicate hx))

theorem y_survives (n : ℕ) (f : Sandwich q A.{u} → k) :
    RowFinite.act (sandwichRows (relation (k:=k))) f (path (List.replicate n yy)) = 0 := by
  rw [sandwich_coeff]
  apply (sumCuts_congr (g:=fun _ _ => 0) _ ?_).trans (sumCuts_zero _)
  intro l t ht
  apply (sumCuts_congr (g:=fun _ _ => 0) _ ?_).trans (sumCuts_zero _)
  intro m r hr
  have h : l ++ (m ++ r) = List.replicate n yy := hr ▸ ht
  have hm := no_x_subword n l m r h
  apply Finset.sum_eq_zero
  intro i _
  have hv (v : PUnit.{u+1}) : v = PUnit.unit := Subsingleton.elim _ _
  rcases i with ⟨i⟩
  cases i
  · simp [cutEval,relation,hv,all_composable,atom_full _ _ (all_composable [xx,xx]),hm]
  · simp [cutEval,relation,hv,all_composable,full]

theorem y_not_in_image (n : ℕ) :
    (Pi.single (path (List.replicate n yy)) (1:k) : q.Path → k) ∉
      Set.range (RowFinite.act (sandwichRows (relation (k:=k)))) := by
  rintro ⟨f,h⟩
  have e := congrFun h (path (List.replicate n yy))
  rw [y_survives] at e
  simp at e

theorem x_square_killed :
    (Pi.single (path [xx,xx]) (1:k) : q.Path → k) ∈
      Set.range (RowFinite.act (sandwichRows (relation (k:=k)))) := by
  let u : q.Path → k := Pi.single (path []) 1
  have hu : u = chart.values (unit (k:=k) (q:=q)) := by
    funext p
    rw [unit,LinearEquiv.apply_symm_apply]
    have h (e : p.arrows = []) : p = path [] := by
      cases p with
      | mk v s h => cases v; cases e; rfl
    by_cases e : p.arrows=[]
    · simp [u,h e,path]
    · have hn : p ≠ path [] := fun e' => e (congrArg GradedQuiver.Path.arrows e')
      simp [u,e,hn]
  have hleft (v : q.Path → k) : prod u v = v := by
    rw [hu]
    let a := chart.values.symm v
    have h := congrArg chart.values (unit_left a)
    funext p
    have hv := product_eq unit a p
    rw [h,LinearEquiv.apply_symm_apply] at hv
    exact hv.symm
  have hright (v : q.Path → k) : prod v u = v := by
    rw [hu]
    let a := chart.values.symm v
    have h := congrArg chart.values (unit_right a)
    funext p
    have hv := product_eq a unit p
    rw [h,LinearEquiv.apply_symm_apply] at hv
    exact hv.symm
  refine ⟨factor xx u u,?_⟩
  rw [sandwich_factor,hright,hleft]
  exact atom_path (path [xx,xx])

#print axioms x_square_killed
#print axioms y_survives
#print axioms y_not_in_image
end HigherReconstruction.PCDual.GZ.Literal.Loop

