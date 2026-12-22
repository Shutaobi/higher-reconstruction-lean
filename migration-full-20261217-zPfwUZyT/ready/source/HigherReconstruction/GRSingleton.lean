import HigherReconstruction.GRGraph

/-!
# The actual one-vertex graph in the one-curve specialization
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

variable {I' J' : Type u} (r : GradedQuiver I' J')
/-- The ordinary quiver with one vertex and s loop labels. -/
def bouquet (J : Type u) : GradedQuiver PUnit.{u+1} J where
  src _ := PUnit.unit
  dst _ := PUnit.unit
  deg _ := 0

def single_vertex (i : I) (h : i ≠ e) (hs : ∀ j : I, j ≠ e → j=i)
    (f : J' ≃ {a : J // survives q e a}) : Relabel q e (bouquet J') where
  v := fun _ => i
  a := fun x => (f x).val
  vinj := fun x y _ => Subsingleton.elim x y
  ainj := Subtype.val_injective.comp f.injective
  vrange := fun j =>
    ⟨fun hj => ⟨PUnit.unit,(hs j hj).symm⟩,by rintro ⟨_,rfl⟩;exact h⟩
  arange := fun x => by
    constructor
    · intro hx
      exact ⟨f.symm ⟨x,hx⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩
    · rintro ⟨y,rfl⟩;exact (f y).property
  src := fun x => hs _ (f x).property.1
  dst := fun x => hs _ (f x).property.2

theorem bouquet_composable (v : PUnit.{u+1}) (w : List (Letter PUnit.{u+1} J)) :
    (gamma (bouquet J)).Composable v w := by
  induction w generalizing v with
  | nil => trivial
  | cons a w ih => exact ⟨Subsingleton.elim _ _,ih _⟩

def bouquetPath (J : Type u) :
    (gamma (bouquet J)).Path ≃ List (Letter PUnit.{u+1} J) where
  toFun p := p.arrows
  invFun w := ⟨PUnit.unit,w,bouquet_composable _ w⟩
  left_inv := by rintro ⟨⟨⟩,w,h⟩;rfl
  right_inv := fun _ => rfl

#print axioms single_vertex
#print axioms bouquetPath
end HigherReconstruction.PCDual.GZ
