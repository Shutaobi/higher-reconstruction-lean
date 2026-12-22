import HigherReconstruction.PeifferCountField
import HigherReconstruction.DiagonalBRTVFiniteWitnessTree21

/-! A common coefficient cover of a fixed finite indexed witness tree.
Payloads use the very same nodes and arrows, and can all be checked
over one chosen lift of a shared parameter. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.FiniteWitnessTree21
open ContactDescent.Small
universe u v w z q
variable {S : Type u} {K : S} {R : S → S → Type v} {C : S → S → Type w}
variable {endpoint : (X Y : S) → C X Y → S}

noncomputable def Payload21 (obj : S → Prop) (ret : ∀ {X Y}, R X Y → Prop)
    (cone : ∀ {X Y}, C X Y → Prop) {Z : S} (t : FiniteWitnessTree21 K R C endpoint Z) : Prop := by
  induction t with
  | seed => exact obj K
  | @retract X Y r child ih => exact obj X ∧ ret r ∧ ih
  | @standardCone X Y c left right ih₁ ih₂ => exact obj (endpoint X Y c) ∧ cone c ∧ ih₁ ∧ ih₂

theorem coverPayload21 {k : Type z} [Field k] (P : Subfield k → Type q)
    (obj : ∀ L : Subfield k, P L → S → Prop)
    (ret : ∀ L : Subfield k, P L → ∀ {X Y : S}, R X Y → Prop)
    (cone : ∀ L : Subfield k, P L → ∀ {X Y : S}, C X Y → Prop)
    (hobj : ∀ X, Cover (fun L => ∀ p : P L, obj L p X))
    (hret : ∀ {X Y : S} (r : R X Y), Cover (fun L => ∀ p : P L, ret L p r))
    (hcone : ∀ {X Y : S} (c : C X Y), Cover (fun L => ∀ p : P L, cone L p c))
    {Z : S} (t : FiniteWitnessTree21 K R C endpoint Z) :
    Cover (fun L => ∀ p : P L, Payload21 (obj L p) (ret L p) (cone L p) t) := by
  induction t with
  | seed => exact hobj K
  | @retract X Y r child ih =>
    exact ((hobj X).both ((hret r).both ih)).imp fun _ ⟨a,b,h⟩ p => ⟨a p,b p,h p⟩
  | @standardCone X Y c left right ih₁ ih₂ =>
    exact ((hobj (endpoint X Y c)).both ((hcone c).both (ih₁.both ih₂))).imp
      fun _ ⟨a,b,h,h'⟩ p => ⟨a p,b p,h p,h' p⟩

#print axioms Payload21
#print axioms coverPayload21
end HigherReconstruction.PointRecovery.Morita.FiniteWitnessTree21
end
