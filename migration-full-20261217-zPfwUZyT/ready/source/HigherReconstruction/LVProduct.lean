import HigherReconstruction.LVPath

/-!
# Convolution and support under the vertex relabeling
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



theorem coeff (x : (gamma q).Path → k) (v : I) (i : U.{u}) (w : List (Letter U.{u} J)) :
    full (gamma q) x v (w.map (letters I J)) =
      full (gamma (bouquet J)) (move q k x) i w := by
  rw [full,dif_pos (all_paths _ _ _),full,dif_pos (all_paths _ _ _)]
  have h : v = default := Subsingleton.elim _ _
  subst v
  rfl

theorem product (x y : (gamma q).Path → k) :
    move q k (convolution (gamma q) x y) =
    convolution (gamma (bouquet J)) (move q k x) (move q k y) := by
  funext p
  change CompletedPathProduct.mul (gamma q) _ _ default (p.arrows.map (letters I J)) = _
  rw [convolution,CompletedPathProduct.mul,CompletedPathProduct.mul,map_cuts]
  apply sumCuts_congr
  intro l t _
  exact congrArg₂ (· * ·) (coeff q x _ _ l) (coeff q y _ _ t)

variable [Fintype J] {W : Series k J} (G : Gamma q W)

def gr := Carry.grading (move q k) G.gr

theorem support_iff (x : (gamma (bouquet J)).Path → k) (n : ℤ) :
    x ∈ (gr q G).C n ↔ ∀ p, -(wordDegree (gamma (bouquet J)) p.arrows:ℤ) ≠ n →
      x p = 0 := by
  obtain ⟨x,rfl⟩ := (move q k).surjective x
  rw [gr,Carry.mem,G.degree]
  constructor
  · intro h p hp
    apply h (paths q p)
    change -(wordDegree (gamma q) (p.arrows.map (letters I J)):ℤ) ≠ n
    rwa [degree]
  · intro h p hp
    obtain ⟨p,rfl⟩ := (paths q).surjective p
    change -(wordDegree (gamma q) (p.arrows.map (letters I J)):ℤ) ≠ n at hp
    rw [degree] at hp
    exact h p hp

theorem direct : DirectSum.IsInternal (part (gr q G)) :=
  internal _ _ (support_iff q G)

theorem rows : Rows (gr q G).d := by
  intro p
  obtain ⟨s,hs⟩ := G.continuous (paths q p)
  refine ⟨s.image (paths q).symm,?_⟩
  intro x y he
  obtain ⟨x,rfl⟩ := (move q k).surjective x
  obtain ⟨y,rfl⟩ := (move q k).surjective y
  unfold gr
  change Carry.conjugate (move q k) G.gr.d (move q k x) p =
    Carry.conjugate (move q k) G.gr.d (move q k y) p
  rw [Carry.conjugate_apply,Carry.conjugate_apply]
  apply hs x y
  intro z hz
  have he' := he _ (Finset.mem_image_of_mem (paths q).symm hz)
  change x (paths q ((paths q).symm z)) = y (paths q ((paths q).symm z)) at he'
  rwa [(paths q).apply_symm_apply] at he'

#print axioms product
#print axioms direct
#print axioms rows
end Vertex
end HigherReconstruction.PCDual.GZ

