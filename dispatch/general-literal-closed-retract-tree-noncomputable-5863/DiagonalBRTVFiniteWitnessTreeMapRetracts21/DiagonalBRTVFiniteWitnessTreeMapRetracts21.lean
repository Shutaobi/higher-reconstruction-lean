import HigherReconstruction.DiagonalBRTVFiniteWitnessTree21

/-! Map only the retract data of a fixed indexed tree, preserving every
closed cone datum and its labelled endpoint. -/
namespace HigherReconstruction.PointRecovery.Morita.FiniteWitnessTree21
universe u v v' w
variable {S : Type u} {K : S} {R : S → S → Type v} {R' : S → S → Type v'}
variable {C : S → S → Type w} {endpoint : (X Y : S) → C X Y → S}

noncomputable def mapRetracts21 (mapNode : ∀ {X Y : S}, R X Y → R' X Y)
    {Z : S} (t : FiniteWitnessTree21 K R C endpoint Z) :
    FiniteWitnessTree21 K R' C endpoint Z := by
  induction t with
  | seed => exact .seed
  | retract r _ ih => exact .retract (mapNode r) ih
  | standardCone c _ _ ih₁ ih₂ => exact .standardCone c ih₁ ih₂

theorem exists_mapRetracts21 (mapNode : ∀ {X Y : S}, R X Y → R' X Y)
    (onto : ∀ {X Y : S} (r : R' X Y), ∃ s : R X Y, mapNode s = r)
    {Z : S} (t : FiniteWitnessTree21 K R' C endpoint Z) :
    ∃ q : FiniteWitnessTree21 K R C endpoint Z, mapRetracts21 mapNode q = t := by
  induction t with
  | seed => exact ⟨.seed,rfl⟩
  | retract r child ih =>
    obtain ⟨s,hs⟩ := onto r
    obtain ⟨q,hq⟩ := ih
    refine ⟨.retract s q,?_⟩
    change FiniteWitnessTree21.retract (mapNode s) (mapRetracts21 mapNode q) =
      FiniteWitnessTree21.retract r child
    rw [hs,hq]
  | standardCone c left right ih₁ ih₂ =>
    obtain ⟨p,hp⟩ := ih₁
    obtain ⟨q,hq⟩ := ih₂
    refine ⟨.standardCone c p q,?_⟩
    change FiniteWitnessTree21.standardCone c (mapRetracts21 mapNode p)
      (mapRetracts21 mapNode q) = FiniteWitnessTree21.standardCone c left right
    rw [hp,hq]

#print axioms mapRetracts21
#print axioms exists_mapRetracts21
end HigherReconstruction.PointRecovery.Morita.FiniteWitnessTree21
