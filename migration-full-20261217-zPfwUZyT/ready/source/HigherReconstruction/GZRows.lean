import HigherReconstruction.GZCore

/-!
# Finite rows in the complete product topology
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

variable {Y : Type u}

/-- Continuity of a linear differential on all coefficient arrays.
Only finitely many input coordinates determine a fixed output. -/
def Rows (d : Module.End k (Y → k)) : Prop :=
  ∀ y, ∃ s : Finset Y, ∀ f g : Y → k, (∀ i ∈ s, f i = g i) → d f y = d g y

theorem rows_ext [DecidableEq Y] {d d' : Module.End k (Y → k)} (h : Rows d) (h' : Rows d')
    (eq : ∀ y : Y, d (fun z => if z = y then 1 else 0) =
                   d' (fun z => if z = y then 1 else 0)) :
    d = d' := by
  apply LinearMap.ext
  intro x
  funext y
  obtain ⟨s,hs⟩ := h y
  obtain ⟨t,ht⟩ := h' y
  let f : Y → Y → k := fun i z => if z = i then 1 else 0
  let z := ∑ i ∈ s ∪ t, x i • f i
  have hz : ∀ i ∈ s ∪ t, x i = z i := by
    intro i hi
    simp [z,Finset.sum_apply,f,hi]
  have he : d z = d' z := by
    unfold z
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (fun a => x i • a) (eq i)
  rw [hs x z (fun i hi => hz i (Finset.mem_union_left t hi)),
      ht x z (fun i hi => hz i (Finset.mem_union_right s hi)),he]

variable {V : Type u} [AddCommGroup V] [Module k V]
    {A : Discrete k V} {D : Pointed A} {q e} (M : Path.Model q e D)

theorem row_aux (x : V) :
    ∃ s : Finset (q.Miss e), ∀ f g : q.Miss e → k, (∀ i ∈ s, f i = g i) →
    M.extend f x = M.extend g x := by
  have hx : x ∈ Submodule.span k (Set.range M.b) := by rw [M.b.span_eq];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    by_cases hp : q.Visits e p
    · exact ⟨∅,fun f g _ => by rw [M.extend_apply,M.extend_apply,dif_pos hp,dif_pos hp]⟩
    · refine ⟨{⟨p,hp⟩},?_⟩
      intro f g he
      rw [M.extend_apply,M.extend_apply,dif_neg hp,dif_neg hp]
      exact he _ (Finset.mem_singleton_self _)
  | zero => exact ⟨∅,fun f g _ => by rw [map_zero,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,?_⟩
    intro f g he
    rw [map_add,map_add,hs f g (fun i hi => he i (Finset.mem_union_left _ hi)),
      ht f g (fun i hi => he i (Finset.mem_union_right _ hi))]
  | smul a x _ hx =>
    obtain ⟨s,hs⟩ := hx
    exact ⟨s,fun f g he => by rw [map_smul,map_smul,hs _ _ he]⟩

theorem rows : Rows M.differential := fun y => row_aux M (A.d (M.b y.val))

#print axioms rows_ext
#print axioms rows
end HigherReconstruction.PCDual.GZ
