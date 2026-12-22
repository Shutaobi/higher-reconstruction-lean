import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31
import HigherReconstruction.DiagonalBRTVOriginalInheritedSecondLocalization31

/-! Apply the named literal Drinfeld theorem and pull its localization
back along an exact source equivalence. Keep the ingress and denominator
equalities explicit and compose them at an abstract ordinary category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {C : Type v} [CategoryTheory.Category.{w} C]
variable {L : Table.{u,u+1,u+1} k X} {Mark : X → Prop}

structure Drinfeld34LiteralPrecompDatum31
    (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Mark)
    (J : C ⥤ OriginalHZeroObj31 Q.dg) (W : MorphismProperty C) where
  E : C ≌ OriginalHZeroObj31 L
  ingress : E.functor ⋙ drinfeld34LiteralHZeroIngress31 Q = J
  denominator : (drinfeld34RepresentedConeFamily31 L Mark).inverseImage E.functor = W
  carrier : Q.ActualLiteralCarrierRead31
  ambientPre : L.Pretriangulated
  markedPre : (L.full (fun A : Subtype Mark => A.val)).Pretriangulated

theorem Drinfeld34LiteralPrecompDatum31.isLocalization31
    {Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Mark}
    {J : C ⥤ OriginalHZeroObj31 Q.dg} {W : MorphismProperty C}
    (D : Drinfeld34LiteralPrecompDatum31 Q J W)
    (hNamed : Drinfeld34PublishedLiteralPretriangulated31 k) : J.IsLocalization W := by
  let V := drinfeld34RepresentedConeFamily31 L Mark
  let H := drinfeld34LiteralHZeroIngress31 Q
  letI : V.RespectsIso := drinfeld34RepresentedCone_respectsIso31 L Mark
  letI : H.IsLocalization V := hNamed L Mark Q D.carrier D.ambientPre D.markedPre
  have h : (D.E.functor ⋙ H).IsLocalization (V.inverseImage D.E.functor) :=
    originalLocalization_precompEquiv_inverseImage31 D.E V H
  have eIngress :
      (D.E.functor ⋙ H).IsLocalization (V.inverseImage D.E.functor) =
        J.IsLocalization (V.inverseImage D.E.functor) :=
    congrArg (fun K : C ⥤ OriginalHZeroObj31 Q.dg => K.IsLocalization (V.inverseImage D.E.functor)) D.ingress
  have eDenom : J.IsLocalization (V.inverseImage D.E.functor) = J.IsLocalization W :=
    congrArg (fun P : MorphismProperty C => J.IsLocalization P) D.denominator
  exact Eq.mp (eIngress.trans eDenom) h

#print axioms Drinfeld34LiteralPrecompDatum31
#print axioms Drinfeld34LiteralPrecompDatum31.isLocalization31
end HigherReconstruction.PointRecovery.Morita.Table
end
