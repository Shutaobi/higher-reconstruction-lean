import HigherReconstruction.DiagonalBRTVResidueGraphCohomologous31

/-! The selected Keller comparison is forced on every degree-zero
graph representative by the literal left restriction. In particular,
choosing a right-side inverse in cohomology cannot change this class. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open Table.Walk Table.Graph PointRecovery.Morita.Hoch
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) (P : Hoch.Panels.{u,u,u+1} k)

private abbrev residueSingletonCategory31 (T : Singularity k R) :=
  Hoch.solo (T.supported.dg.atLabel (originalResidueInSupport31 T))

theorem originalResidueLiteralPull_rightGraphClass31
    (c : Walk.Cycle (originalResidueGraph31 S) 0) :
    (originalResidueLiteralPull31 S P).run.run (-1)
      ((P.large.atCat (S.supported)).cls (originalResidueGraphRightCycle31 S c)) =
    (P.small.atCat (residueSingletonCategory31 S)).cls (originalResidueGraphLeftCycle31 S c) := by
  exact ((originalResidueLiteralPull31 S P).induces _).trans
    (((P.small.atCat (residueSingletonCategory31 S)).exactness _ _).2 (originalResidueGraph_cohomologous31 S c)).symm

theorem originalResidueLiteralPull_for_any_class31 (x : (P.large.atCat (S.supported)).groups.X (-1)) :
    ∃ c : Walk.Cycle (originalResidueGraph31 S) 0,
      (P.large.atCat (S.supported)).cls (originalResidueGraphRightCycle31 S c) = x ∧
      (P.small.atCat (residueSingletonCategory31 S)).cls (originalResidueGraphLeftCycle31 S c) =
        (originalResidueLiteralPull31 S P).run.run (-1) x := by
  let G := attach (C:=(residueSingletonCategory31 S)) (D:=(S.supported)) (originalResidueFullSingleton31 S)
  let R := P.large.restrict (C:=(S.supported)) (D:=G) (right (originalResidueFullSingleton31 S)) (right_total (originalResidueFullSingleton31 S))
  obtain ⟨y,hy⟩ := (originalResidueGraph_rightQuasi31 S P (-1)).surjective x
  obtain ⟨c,hc⟩ := (P.large.atCat G).onto y
  have h1 : (P.large.atCat (S.supported)).cls (originalResidueGraphRightCycle31 S c) = x :=
    (R.induces c).symm.trans ((congrArg (R.run.run (-1)) hc).trans hy)
  exact ⟨c,h1,(originalResidueLiteralPull_rightGraphClass31 S P c).symm.trans
    (congrArg ((originalResidueLiteralPull31 S P).run.run (-1)) h1)⟩

#print axioms originalResidueLiteralPull_rightGraphClass31
#print axioms originalResidueLiteralPull_for_any_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
