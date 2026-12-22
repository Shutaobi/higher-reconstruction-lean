import HigherReconstruction.FCDrop
import HigherReconstruction.FDDimension

/-!
# Auslander–Buchsbaum upper bound from the two actual regular sequences
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] [Module.Finite S M]

/-- Actual system of regular parameters, with no homological assumption. -/
def Parameters (S : Type u) [CommRing S] [IsLocalRing S] (d : ℕ) : Prop :=
  ∃ l : List S, l.length = d ∧ ideal l = maximalIdeal S ∧ Weak S l

theorem ab {d : ℕ} (p : Parameters S d) (l : List S)
    (hm : ∀ x ∈ l, x ∈ maximalIdeal S) (reg : Regular M l)
    {n : ℕ} (hd : n + l.length = d) : Bound S n M := by
  obtain ⟨a,ha,gen,h⟩ := p
  apply drop l hm reg
  rw [hd,←ha]
  exact dimension a gen h

omit [IsLocalRing S] [IsDomain S] in
theorem one_step (b : Bound S 1 M) :
    ∃ m n : ℕ, Nonempty (Slice S (Fin m → S) (Fin n → S) M) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' S M
  have h := bound_step b (cover p hp)
  rw [Bound] at h
  letI := h
  let c := Module.Free.chooseBasis S (LinearMap.ker p)
  let a := (c.reindex (Fintype.equivFin _)).equivFun.symm
  refine ⟨_,n,⟨⟨(LinearMap.ker p).subtype.comp a.toLinearMap,p,
    (LinearMap.ker p).injective_subtype.comp a.injective,hp,?_⟩⟩⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := a.surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  · rintro ⟨y,rfl⟩
    exact (a y).property

#print axioms ab
#print axioms one_step
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

