import HigherReconstruction.PaperJoins.Sec075OriginalUndeletedVertexLetters
import HigherReconstruction.GRProduct
import HigherReconstruction.GRSingleton

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalOneVertex

open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts wordDegree)
open HigherReconstruction.Moser
open Ordinary Jacobi
open scoped Classical

universe u
variable {k I J A : Type u} [Field k] [Fintype J] [Ring A] [Algebra k A] [IsLocalRing A]
    {q : GradedQuiver I J} {W : Series k J}

/-- The actual gamma path condition, not an assumed equivalence of graphs. -/
theorem comp_at (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (v : I) (w : List (Letter I J)) : (gamma q).Composable v w := by
  induction w generalizing v with
  | nil => trivial
  | cons a t ih => exact ⟨Gamma.single G φ _ _, ih _⟩

theorem map_back {X Y : Type u} (e : X ≃ Y) (w : List X) :
    (w.map e).map e.symm = w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg₂ List.cons (e.symm_apply_apply x) ih

private theorem same_path {V A' : Type u} {r : GradedQuiver V A'} {p s : r.Path}
    (h : p.start = s.start) (h' : p.arrows = s.arrows) : p = s := by
  rcases p with ⟨v,w,hv⟩
  rcases s with ⟨v',w',hv'⟩
  cases h
  cases h'
  rfl

variable (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)

def paths : (gamma q).Path ≃ (gamma (bouquet J)).Path where
  toFun p := ⟨PUnit.unit, p.arrows.map (letters G φ), bouquet_composable _ _⟩
  invFun p := ⟨vtx G φ, p.arrows.map (letters G φ).symm, comp_at G φ _ _⟩
  left_inv p := same_path (vtx_eq G φ p.start).symm (map_back (letters G φ) p.arrows)
  right_inv p := same_path (Subsingleton.elim _ _) (map_back (letters G φ).symm p.arrows)

theorem wt (p : (gamma q).Path) :
    wordDegree (gamma (bouquet J)) ((paths G φ p).arrows) = wordDegree (gamma q) p.arrows := by
  have hd : (gamma (bouquet J)).deg ∘ (letters G φ) = (gamma q).deg := by
    funext a
    rcases a with ((a|a)|i) <;> rfl
  change ((p.arrows.map (letters G φ)).map (gamma (bouquet J)).deg).sum =
    (p.arrows.map (gamma q).deg).sum
  rw [List.map_map, hd]

theorem wt_back (p : (gamma (bouquet J)).Path) :
    wordDegree (gamma q) (((paths G φ).symm p).arrows) = wordDegree (gamma (bouquet J)) p.arrows := by
  simpa only [Equiv.apply_symm_apply] using (wt G φ ((paths G φ).symm p)).symm

theorem cuts_forward (p : (gamma q).Path)
    (c : List (Letter PUnit.{u+1} J) → List (Letter PUnit.{u+1} J) → k) :
    sumCuts c (paths G φ p).arrows =
      sumCuts (fun l r => c (l.map (letters G φ)) (r.map (letters G φ))) p.arrows :=
  map_cuts (letters G φ) c p.arrows

theorem cuts_backward (p : (gamma (bouquet J)).Path)
    (c : List (Letter I J) → List (Letter I J) → k) :
    sumCuts c ((paths G φ).symm p).arrows =
      sumCuts (fun l r => c (l.map (letters G φ).symm) (r.map (letters G φ).symm)) p.arrows :=
  map_cuts (letters G φ).symm c p.arrows

#print axioms comp_at
#print axioms paths
#print axioms wt
#print axioms wt_back
#print axioms cuts_forward
#print axioms cuts_backward
end HigherReconstruction.PCDual.GZ.OriginalOneVertex
end