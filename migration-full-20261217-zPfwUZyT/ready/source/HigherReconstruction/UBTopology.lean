import HigherReconstruction.UBLift

/-!
# Closedness and the induced topology of good truncation
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Unbounded

variable {A : Space k V} {B : Space k W}
namespace Space
variable (A)

theorem annihilator_closed (S : Set V) :
    @IsClosed _ (weak k V) {l : Dual k V | ∀ x ∈ S, l x = 0} := by
  letI := weak k V
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  have he : {l : Dual k V | ∀ x ∈ S, l x = 0} =
      ⋂ x : S, {l : Dual k V | l x.val = 0} := by
    ext l;rw [Set.mem_iInter]
    exact ⟨fun h x => h x.val x.property,fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact isClosed_iInter (fun x => (isClosed_discrete ({0} : Set k)).preimage (eval_continuous x.val))

theorem range_closed : @IsClosed _ (weak k V) (Set.range A.incl.f) := by
  have he : Set.range A.incl.f = {l : Dual k V | ∀ x ∈ A.drop, l x = 0} :=
    Set.ext (fun l => A.cochain_iff l)
  rw [he]
  exact annihilator_closed _

theorem closed_cycles_zero :
    @IsClosed _ (weak k V) {l : Dual k V | l∈A.pc.C 0 ∧ A.pc.d l=0} := by
  have he : {l : Dual k V | l∈A.pc.C 0 ∧ A.pc.d l=0} =
      {l : Dual k V | ∀ x∈{v | ∃ i, i≠(0:ℤ) ∧ v∈A.C i}, l x=0} ∩
      {l : Dual k V | ∀ x∈Set.range A.d, l x=0} := by
    ext l
    constructor
    · rintro ⟨h,g⟩
      constructor
      · rintro x ⟨i,hi,hx⟩;exact h i hi x hx
      · rintro _ ⟨x,rfl⟩;exact LinearMap.congr_fun g x
    · rintro ⟨h,g⟩
      exact ⟨fun i hi x hx => h x ⟨i,hi,hx⟩,LinearMap.ext (fun x => g _ ⟨x,rfl⟩)⟩
  rw [he]
  letI := weak k V
  exact IsClosed.inter (annihilator_closed _) (annihilator_closed _)

theorem subspace : weak k A.quotient =
    TopologicalSpace.induced A.incl.f (weak k V) := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp A.continuous
  · apply continuous_id_iff_le.mp
    letI := weak k V
    letI := TopologicalSpace.induced A.incl.f (weak k V)
    letI : TopologicalSpace k := ⊥
    apply continuous_point
    intro w
    obtain ⟨v,rfl⟩ := A.onto w
    exact (eval_continuous v).comp (continuous_induced_dom (f:=A.incl.f))

#print axioms closed_cycles_zero
#print axioms range_closed
#print axioms subspace
end Space
end Unbounded
end HigherReconstruction.PCDual
