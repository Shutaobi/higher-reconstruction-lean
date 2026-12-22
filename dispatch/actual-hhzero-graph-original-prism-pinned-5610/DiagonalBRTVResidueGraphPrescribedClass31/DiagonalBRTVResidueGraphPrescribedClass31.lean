import HigherReconstruction.DiagonalBRTVResidueGraphRightClass31

/-! For two *specified* original representatives, evaluation at the
same marked object is not a test of equality in HH⁰. The exact test
for the fixed residue pull is a single cocycle on the genuine graph,
restricting to both classes. The scalar range is only the k-line;
it is not the Peiffer center-cyclic submodule. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open Table.Walk PointRecovery.Morita.Hoch
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) (P : Hoch.Panels.{u,u,u+1} k)

private abbrev prescribedResidueSingleton31 (T : Singularity k R) :=
  Hoch.solo (T.supported.dg.atLabel (originalResidueInSupport31 T))
local notation "C₀" => prescribedResidueSingleton31 S
local notation "M₀" => P.large.atCat S.supported
local notation "N₀" => P.small.atCat (C₀)
local notation "ρ₀" => originalResidueLiteralPull31 S P

variable (z : Walk.Cycle S.supported.dg 0) (w : Walk.Cycle (C₀).dg 0)

theorem originalResidueGraph_prescribedClass_iff31 :
    (ρ₀).run.run (-1) ((M₀).cls z) = (N₀).cls w ↔
      ∃ c : Walk.Cycle (originalResidueGraph31 S) 0,
        Cohomologous (originalResidueGraphRightCycle31 S c) z ∧
        Cohomologous (originalResidueGraphLeftCycle31 S c) w := by
  constructor
  · intro h
    obtain ⟨c,hr,hl⟩ := originalResidueLiteralPull_for_any_class31 S P ((M₀).cls z)
    exact ⟨c, ((M₀).exactness _ _).mp hr, ((N₀).exactness _ _).mp (hl.trans h)⟩
  · rintro ⟨c,hr,hl⟩
    have h₁ := ((M₀).exactness _ _).mpr hr
    have h₂ := ((N₀).exactness _ _).mpr hl
    exact (congrArg ((ρ₀).run.run (-1)) h₁.symm).trans
      ((originalResidueLiteralPull_rightGraphClass31 S P c).trans h₂)

theorem originalResidueGraph_prescribedScalarRange31
    (c : Walk.Cycle (originalResidueGraph31 S) 0)
    (hr : Cohomologous (originalResidueGraphRightCycle31 S c) z)
    (hl : Cohomologous (originalResidueGraphLeftCycle31 S c) w) :
    Set.range (fun a : k => (ρ₀).run.run (-1) (a • (M₀).cls z)) =
      Set.range (fun a : k => a • (N₀).cls w) := by
  have h := (originalResidueGraph_prescribedClass_iff31 S P z w).mpr ⟨c,hr,hl⟩
  have hs (a : k) : (ρ₀).run.run (-1) (a • (M₀).cls z) = a • (N₀).cls w :=
    (map_smul _ _ _).trans (congrArg (fun y => a • y) h)
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,(hs a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,hs a⟩

#print axioms originalResidueGraph_prescribedClass_iff31
#print axioms originalResidueGraph_prescribedScalarRange31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
