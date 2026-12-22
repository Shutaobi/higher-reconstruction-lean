import HigherReconstruction.LVPath

/-!
# Potential and moment coefficients after replacing the sole vertex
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



omit [Unique I] in
theorem normal {W : Series k J} (h : Normal q W) : Normal (bouquet J) W := by
  intro n
  suffices hx : cycles q k n ≤ cycles (bouquet J) k n from hx (h n)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,hn,h₀,rfl⟩
  exact Submodule.subset_span ⟨w,⟨PUnit.unit,all_paths _ _ _,Subsingleton.elim _ _⟩,hn,h₀,rfl⟩

theorem moment_eq (k : Type u) [Field k] (i : I) (j : U.{u}) (s : Finset J) :
    moment q k i s = moment (bouquet J) k j s := by
  unfold moment
  apply Finset.sum_congr rfl
  intro a _
  unfold momentTerm
  rw [if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _),
    if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _)]

theorem original_range (x : J) (y : Letter U.{u} J) (h : original x = letters I J y) :
    ∃ z, original z = y := by
  rcases y with (a|a)|i
  · exact ⟨a,rfl⟩
  · cases h
  · cases h

theorem paired_range (x : J ⊕ J) (y : Letter U.{u} J) (h : double x = letters I J y) :
    ∃ z, double z = y := by
  rcases y with a|i
  · exact ⟨a,rfl⟩
  · cases h

theorem gradient_eq (W : Series k J) (a : J) :
    move q k (gradient q W a) = gradient (bouquet J) W a := by
  funext p
  change gradient q W a (paths q p) = _
  unfold gradient
  rw [if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _)]
  apply read_naturality original original id (letters I J)
      (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
      (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
      (fun _ => rfl) original_range
  intro w
  rw [List.map_id]

theorem bracket_eq (k : Type u) [Field k] (i : I) (j : U.{u}) (s : Finset J) :
    move q k (bracket q k s i) = bracket (bouquet J) k s j := by
  funext p
  change bracket q k s i (paths q p) = _
  unfold bracket
  rw [if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _)]
  apply read_naturality double double id (letters I J)
      (fun _ _ h => Sum.inl.inj h) (fun _ _ h => Sum.inl.inj h)
      (fun _ => rfl) paired_range
  intro w
  rw [List.map_id,moment_eq q k i j]
  unfold moment
  apply congrArg (fun z : Poly k (J ⊕ J) => z w)
  apply Finset.sum_congr rfl
  intro a _
  unfold momentTerm
  rw [if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _),
    if_pos (Subsingleton.elim _ _),if_pos (Subsingleton.elim _ _)]

#print axioms normal
#print axioms gradient_eq
#print axioms bracket_eq
end Vertex
end HigherReconstruction.PCDual.GZ

