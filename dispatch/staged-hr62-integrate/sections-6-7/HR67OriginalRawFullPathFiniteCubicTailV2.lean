import HigherReconstruction.HR67OriginalRawFullPathCubicRadical
import HigherReconstruction.GZSandwichBoundaryWord

/-! A single actual path of length at least three, and a finite
linear combination of such words, evaluate under the same original
Raw F in the cube of the actual End radical. There is no topological
closure or infinite-series passage in this argument. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords PCDual.GZ.AdicRadical
open scoped Classical BigOperators

private theorem originalRawList_length_three {B : Type} (t : List B) (h : t.length = 3) :
    ∃ u v w, t = [u, v, w] := by
  cases t with
  | nil => simp at h
  | cons u t =>
    cases t with
    | nil => simp at h
    | cons v t =>
      cases t with
      | nil => simp at h
      | cons w t =>
        have ht : t = [] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at h
          omega)
        subst t
        exact ⟨u, v, w, rfl⟩

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Aq" => (OriginalFullPathRing k (PCDual.GZ.gamma q))
local notation "Λ" => (Module.End R (R × M))

include D in
theorem originalRawFullPathEndHom_atom_length_ge_three_mem_radical_cube
    (p : (PCDual.GZ.gamma q).Path) (hp : 3 ≤ p.arrows.length) :
    originalRawFullPathEndHom E F (Literal.atom (k:=k) (q:=Γq) p.start p.arrows) ∈
      (radical Λ)^3 := by
  let f : Aq →ₐ[k] Λ := originalRawFullPathEndHom E F
  let n := p.arrows.length - 3
  let l := p.arrows.take n
  let t := p.arrows.drop n
  have htake : l ++ t = p.arrows := List.take_append_drop n p.arrows
  have htLen : t.length = 3 := by
    change (p.arrows.drop (p.arrows.length - 3)).length = 3
    rw [List.length_drop]
    omega
  obtain ⟨u, v, w, ht⟩ := originalRawList_length_three t htLen
  have hword : l ++ [u, v, w] = p.arrows :=
    (congrArg (fun s : List (Letter (Option Unit) J) => l ++ s) ht.symm).trans htake
  have hc : (PCDual.GZ.gamma q).Composable p.start (l ++ [u, v, w]) := by
    rw [hword]
    exact p.valid
  let j := finish Γq p.start l
  have hs : (PCDual.GZ.gamma q).Composable j [u, v, w] :=
    ((composable_append (q:=Γq) p.start l [u, v, w]).mp hc).2
  let left : Aq := Literal.atom (q:=Γq) p.start l
  let right : Aq := Literal.atom (q:=Γq) j [u, v, w]
  have hprod : left * right = Literal.atom (k:=k) (q:=Γq) p.start p.arrows := by
    change prod left right = _
    exact (atom_append (q:=Γq) p.start l [u, v, w] hc).trans
      (congrArg (Literal.atom (k:=k) (q:=Γq) p.start) hword)
  have hr : f right ∈ (radical Λ)^3 :=
    originalRawFullPathEndHom_atom_three_mem_radical_cube E F D j u v w hs
  change f (Literal.atom (q:=Γq) p.start p.arrows) ∈ (radical Λ)^3
  rw [← hprod, map_mul]
  change f left • f right ∈ (radical Λ)^3
  exact Submodule.smul_mem _ (f left) hr

include D in
theorem originalRawFullPathEndHom_finite_word_tail_mem_radical_cube
    (s : Finset (PCDual.GZ.gamma q).Path) (c : (PCDual.GZ.gamma q).Path → k)
    (hs : ∀ p ∈ s, 3 ≤ p.arrows.length) :
    originalRawFullPathEndHom E F
      (∑ p ∈ s, @Mul.mul Aq (inferInstance : Mul Aq) (algebraMap k Aq (c p))
        (Literal.atom (k:=k) (q:=Γq) p.start p.arrows)) ∈
        (radical Λ)^3 := by
  let f : Aq →ₐ[k] Λ := originalRawFullPathEndHom E F
  change f (∑ p ∈ s, @Mul.mul Aq (inferInstance : Mul Aq) (algebraMap k Aq (c p))
        (Literal.atom (k:=k) (q:=Γq) p.start p.arrows)) ∈
    (radical Λ)^3
  rw [map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [map_mul]
  change f (algebraMap k Aq (c p)) • f (Literal.atom (k:=k) (q:=Γq) p.start p.arrows) ∈
    (radical Λ)^3
  exact Submodule.smul_mem _ _
    (originalRawFullPathEndHom_atom_length_ge_three_mem_radical_cube E F D p (hs p hp))

#print axioms originalRawFullPathEndHom_atom_length_ge_three_mem_radical_cube
#print axioms originalRawFullPathEndHom_finite_word_tail_mem_radical_cube
end HigherReconstruction.FiniteQuotient.Recognition
end
