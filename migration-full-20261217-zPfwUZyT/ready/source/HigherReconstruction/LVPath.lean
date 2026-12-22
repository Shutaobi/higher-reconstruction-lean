import HigherReconstruction.GRFinal

/-!
# Reindexing the full completed alphabet when there is exactly one vertex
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
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) [Unique I]
open Ordinary
namespace Vertex



abbrev U := PUnit.{u+1}

theorem all_paths (i : I) (w : List J) : q.Composable i w := by
  induction w generalizing i with
  | nil => trivial
  | cons a w ih => exact ⟨Subsingleton.elim _ _,ih _⟩

def point (I : Type u) [Unique I] : U.{u} ≃ I where
  toFun _ := default
  invFun _ := PUnit.unit
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

def letters (I J : Type u) [Unique I] : Letter U.{u} J ≃ Letter I J :=
  Equiv.sumCongr (Equiv.refl _) (point I)

theorem weight (x : Letter U.{u} J) :
    (gamma q).deg (letters I J x) = (gamma (bouquet J)).deg x := by
  rcases x with (a|a)|i <;> rfl

theorem degree (w : List (Letter U.{u} J)) :
    wordDegree (gamma q) (w.map (letters I J)) = wordDegree (gamma (bouquet J)) w := by
  simp only [wordDegree,List.map_map]
  rw [show ((gamma q).deg ∘ letters I J) = (gamma (bouquet J)).deg from funext (weight q)]

def paths : (gamma (bouquet J)).Path ≃ (gamma q).Path where
  toFun p := ⟨default, p.arrows.map (letters I J),all_paths _ _ _⟩
  invFun p := ⟨PUnit.unit,p.arrows.map (letters I J).symm,all_paths _ _ _⟩
  left_inv := by
    rintro ⟨⟨⟩,w,hw⟩
    simp only [List.map_map,Equiv.symm_comp_self,List.map_id]
  right_inv := by
    rintro ⟨i,w,hw⟩
    have hi : i=default := Subsingleton.elim _ _
    subst i
    simp only [List.map_map,Equiv.self_comp_symm,List.map_id]

def move (k : Type u) [Field k] :
    ((gamma q).Path → k) ≃ₗ[k] ((gamma (bouquet J)).Path → k) where
  toFun f p := f (paths q p)
  invFun g p := g ((paths q).symm p)
  left_inv f := funext fun p => congrArg f ((paths q).apply_symm_apply p)
  right_inv g := funext fun p => congrArg g ((paths q).symm_apply_apply p)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem single (k : Type u) [Field k] (i : I) (j : U.{u}) (w : List (Letter U.{u} J)) :
    move q k (monomial (gamma q) k i (w.map (letters I J))) =
      monomial (gamma (bouquet J)) k j w := by
  funext p
  change monomial (gamma q) k i _ (paths q p) = _
  unfold monomial
  have he : (paths q p).arrows = w.map (letters I J) ↔ p.arrows=w :=
    (List.map_injective_iff.mpr (letters I J).injective).eq_iff
  simp only [Subsingleton.elim (paths q p).start i,Subsingleton.elim p.start j,
    he,true_and]

#print axioms paths
#print axioms single
end Vertex
end HigherReconstruction.PCDual.GZ

