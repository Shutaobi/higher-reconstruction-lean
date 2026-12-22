import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightWordFlag31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSubword31

/-! Success of the actual right subword classifier is precisely the
structural all-right flag, independently of slot coefficients. -/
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

theorem originalResidueGraphRightSubword_isSome31 {X : S.supported.Obj}
    {y : Unit ⊕ S.supported.Obj} (W : Table.Walk (G) (.inr X) y) :
    (originalResidueGraphFindRightSubword31 S W).isSome =
      originalResidueGraphRightWordFlag31 S W := by
  refine Table.Walk.rec (motive:=fun z v =>
    (originalResidueGraphFindRightSubword31 S v).isSome = originalResidueGraphRightWordFlag31 S v)
    rfl ?_ W
  intro y₀ z₀ p a V ih
  cases z₀ with
  | inl j =>
    cases y₀ <;> rfl
  | inr Z =>
    cases y₀ with
    | inl i =>
      exact (originalResidueGraphRightWordFlag_end_left31 S V).symm
    | inr Y =>
      have hm (o : Option (originalResidueGraphRightSubword31 S X (.inr Y) V)) :
          (originalResidueGraphRightSubwordStep31 S a V o).isSome = o.isSome := by
        cases o <;> rfl
      exact (hm (originalResidueGraphFindRightSubword31 S V)).trans ih

theorem originalResidueGraphRightSubword_none31 {X : S.supported.Obj}
    {y : Unit ⊕ S.supported.Obj} (W : Table.Walk (G) (.inr X) y)
    (h : originalResidueGraphRightWordFlag31 S W=false) :
    originalResidueGraphFindRightSubword31 S W = none := by
  have h₀ : (originalResidueGraphFindRightSubword31 S W).isSome = false :=
    (originalResidueGraphRightSubword_isSome31 S W).trans h
  cases hc : originalResidueGraphFindRightSubword31 S W with
  | none => rfl
  | some U =>
    have e : true=false := (congrArg Option.isSome hc).symm.trans h₀
    cases e

#print axioms originalResidueGraphRightSubword_isSome31
#print axioms originalResidueGraphRightSubword_none31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
