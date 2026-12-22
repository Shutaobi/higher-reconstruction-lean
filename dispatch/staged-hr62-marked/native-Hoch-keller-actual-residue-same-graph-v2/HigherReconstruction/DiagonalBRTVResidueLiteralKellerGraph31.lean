import HigherReconstruction.DiagonalBRTVResidueSupportedDense31
import HigherReconstruction.DiagonalWalkPanels

/-! The graph used by the actual residue singleton compares the original
supported dg table, not a category with only a cohomology-equivalent
endomorphism ring. Keller's bimodule slot, its two actions, and the
chosen right restriction all use this very same inclusion. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk Table.Graph
open PointRecovery.Morita.Hoch
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)

abbrev originalResidueGraph31 :=
  glue (originalResidueFullSingleton31 S)

theorem originalResidueGraph_mixed31 (X : S.supported.Obj) :
    (originalResidueGraph31 S).hom (.inr X) (.inl ()) =
      S.supported.dg.hom X (originalResidueInSupport31 S) := rfl

theorem originalResidueGraph_sourceAction31
    {X Y : S.supported.Obj} {i j n : ℤ} (e : i+j=n)
    (a : (S.supported.dg.hom Y (originalResidueInSupport31 S)).X i)
    (b : (S.supported.dg.hom X Y).X j) :
    (originalResidueGraph31 S).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) e a b =
      S.supported.dg.m e a b := rfl

theorem originalResidueGraph_targetAction31
    {X : S.supported.Obj} {i j n : ℤ} (e : i+j=n)
    (a : (S.supported.dg.hom (originalResidueInSupport31 S) (originalResidueInSupport31 S)).X i)
    (b : (S.supported.dg.hom X (originalResidueInSupport31 S)).X j) :
    (originalResidueGraph31 S).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) e a b =
      S.supported.dg.m e a b := rfl

def originalResidueTotal31 : Total (originalResidueFullSingleton31 S)
  | (),(),n => originalResidueFullSingleton_bij31 S n

def originalResidueLiteralPull31 (P : Hoch.Panels.{u,u,u+1} k) :=
  P.across (C:=Hoch.solo (S.supported.dg.atLabel (originalResidueInSupport31 S)))
    (D:=S.supported) (originalResidueFullSingleton31 S) (originalResidueTotal31 S)

theorem originalResidueGraph_rightQuasi31 (P : Hoch.Panels.{u,u,u+1} k) :
    (P.large.restrict (C:=S.supported)
      (D:=attach (C:=Hoch.solo (S.supported.dg.atLabel (originalResidueInSupport31 S)))
        (D:=S.supported) (originalResidueFullSingleton31 S))
      (right (originalResidueFullSingleton31 S))
      (right_total (originalResidueFullSingleton31 S))).run.Bij :=
  P.quasi (C:=Hoch.solo (S.supported.dg.atLabel (originalResidueInSupport31 S)))
    (D:=S.supported) (originalResidueFullSingleton31 S)

#print axioms originalResidueGraph_mixed31
#print axioms originalResidueGraph_sourceAction31
#print axioms originalResidueGraph_targetAction31
#print axioms originalResidueGraph_rightQuasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
