import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSubwordFlag31

/-! A true structural right flag gives both original right labels
and a literal original native preimage, not a class lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

theorem originalResidueGraphRightWordFlag_start_left31 {i : Unit} {y : Unit ⊕ S.supported.Obj}
    (W : Table.Walk (G) (.inl i) y) : originalResidueGraphRightWordFlag31 S W = false := by
  refine Table.Walk.rec (motive:=fun _ w => originalResidueGraphRightWordFlag31 S w=false)
    rfl ?_ W
  intro y₀ z₀ p a U ih
  rw [originalResidueGraphRightWordFlag_cons31,ih,Bool.and_false]

theorem originalResidueGraphRightWordFlag_ends31 {x y : Unit ⊕ S.supported.Obj}
    (W : Table.Walk (G) x y) (h : originalResidueGraphRightWordFlag31 S W=true) :
    (∃ X : S.supported.Obj, x=.inr X) ∧ (∃ Y : S.supported.Obj, y=.inr Y) := by
  constructor
  · cases x with
    | inl i =>
      have e : false=true := (originalResidueGraphRightWordFlag_start_left31 S W).symm.trans h
      cases e
    | inr X => exact ⟨X,rfl⟩
  · cases y with
    | inl i =>
      have e : false=true := (originalResidueGraphRightWordFlag_end_left31 S W).symm.trans h
      cases e
    | inr Y => exact ⟨Y,rfl⟩

theorem originalResidueGraphRightWordFlag_exists_map31 {X Y : S.supported.Obj}
    (W : Table.Walk (G) (.inr X) (.inr Y)) (h : originalResidueGraphRightWordFlag31 S W=true) :
    ∃ U : Table.Walk (D) X Y, U.map (J)=W := by
  have he := (originalResidueGraphRightSubword_isSome31 S W).trans h
  cases hc : originalResidueGraphFindRightSubword31 S W with
  | none =>
    have h' : false=true := (congrArg Option.isSome hc).symm.trans he
    cases h'
  | some U =>
    let u : { V : Table.Walk (D) X Y // V.map (J)=W } := U
    exact ⟨u.val,u.property⟩

#print axioms originalResidueGraphRightWordFlag_ends31
#print axioms originalResidueGraphRightWordFlag_exists_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
