import HigherReconstruction.HJSyzygy
import HigherReconstruction.HJSubstitute

/-!
# Ordinary two-dimensional McKay classification implies a unique syzygy involution
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000



open Depth IsLocalRing
variable [IsLocalRing R]

/-- Ordinary classification of all nonzero finite MCM modules and uniqueness
of nonfree multiplicities, with no assumption referring to syzygies. -/
structure Classification (R : Type u) [CommRing R] [IsLocalRing R]
    (A : V → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] : Prop where
  finite : ∀ i, Module.Finite R (A i)
  depth : ∀ i, AtLeast R (A i) 2
  decompose : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    AtLeast R M 2 → ∃ l, Form R A M l
  unique : Unique R A

variable (c : Classification R A)

include c in
theorem Classification.labels {x y : R} (h : FibreLift.Pair x y R)
    (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R) (p : Cycle R M) :
    ∃ l, Form R A p.B l := by
  rcases subsingleton_or_nontrivial p.B with v|v
  · letI := Module.Free.of_subsingleton R p.B
    exact ⟨[],Form.free _⟩
  · have hm : ∀ a ∈ [y,x], a ∈ maximalIdeal R := by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact hy
      · exact hx
    exact c.decompose _ ⟨[y,x],rfl,hm,Trace.regular_of_weak hm (p.depth h)⟩

/-- For *all* finite free presentations, the nonfree syzygy has
exactly the one specified mark. Thus the permutation is independent
of all the choices made in computing it. -/
def Action (R : Type u) [CommRing R] (A : V → Type u) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] (σ : Equiv.Perm V) : Prop :=
  ∀ (i : V) (l : List V), First R A (A i) l ↔ l=[σ i]

include c in
theorem Classification.involution {S : Type u} [CommRing S] [IsLocalRing S]
    [IsDomain S] [IsNoetherianRing S] [Algebra S R]
    (h : Hyp S R) (sys : Parameters S (2+1)) {x y : R} (p : FibreLift.Pair x y R)
    (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R) :
    ∃ σ : Equiv.Perm V, Function.Involutive σ ∧ Action R A σ ∧
      ∃ C : ∀ i, Cycle R (A i), ∀ i, Nonempty (StablePair R (A (σ i)) (C i).B) := by
  letI := c.finite
  let C (i : V) := Classical.choice (two h sys (c.depth i))
  obtain ⟨σ,inv,f,w⟩ := substitute c.unique C (fun i => c.labels p hx hy (C i))
  refine ⟨σ,inv,?_,C,w⟩
  intro i l
  have k : First R A (A i) [σ i] :=
    ⟨(C i).B,Fin (C i).n → R,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,⟨(C i).p⟩,f i⟩
  exact ⟨fun z => List.perm_singleton.mp (First.unique c.unique z k),fun e => e.symm ▸ k⟩

omit [IsLocalRing R] in
theorem Action.unique {σ τ : Equiv.Perm V} (h : Action R A σ) (g : Action R A τ) :
    σ = τ := by
  ext i
  exact (List.cons.inj ((g i _).mp ((h i _).mpr rfl))).1

#print axioms Classification
#print axioms Classification.labels
#print axioms Classification.involution
#print axioms Action.unique

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

