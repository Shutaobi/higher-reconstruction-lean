import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfPositiveRight21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfLeft21

/-! The original two diagram comparisons on the same W and S', with the
positive cone projection. Record both Hom-side reads as ordinary
compositions. Neither Dist nor a triangulated geometric comparison is
inferred from this diagram. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalFixedStableRowsQPerfDiagram21 [Module.Projective R J'.M] :
    {d : ((qAc R ⋙ qPerf31 R).obj
           (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g) ≅
         (qAc R ⋙ qPerf31 R).obj (object W)) ×
       ((qAc R ⋙ qPerf31 R).obj (object S') ≅
         (qAc R ⋙ qPerf31 R).obj (nativeShift31 (object (s.entryCok Q.down)) 1)) //
       ((qAc R ⋙ qPerf31 R).map
          (literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) ≫
          d.1.hom =
         (qAc R ⋙ qPerf31 R).map
          (show object (s.entryCok T.down) ⟶ object W from
            SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i)) ∧
       (d.1.hom ≫ (qAc R ⋙ qPerf31 R).map
          (show object W ⟶ object S' from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p) ≫
          d.2.hom =
         (qAc R ⋙ qPerf31 R).map
          (ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g))} :=
  ⟨⟨(literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1,
      literalFixedStableRowsPositiveSuspensionIso21 s J' S' top⟩,
    ⟨literalFixedStableRows_qPerfLeft21 s J' W S' top bot g b' hl hr,
      literalFixedStableRows_qPerfRightPositive21 s J' W S' top bot g b' hl hr⟩⟩

theorem literalFixedStableRows_qPerfBivariantPositive21 [Module.Projective R J'.M]
    {Y Z : SecondDerived31 R}
    (x : Y ⟶ (qAc R ⋙ qPerf31 R).obj
      (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g))
    (y : (qAc R ⋙ qPerf31 R).obj (nativeShift31 (object (s.entryCok Q.down)) 1) ⟶ Z) :
    let d := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
    let p := (qAc R ⋙ qPerf31 R).map
      (show object W ⟶ object S' from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p)
    let j := (qAc R ⋙ qPerf31 R).map
      (ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g);
    (x ≫ d.1.1.hom ≫ p ≫ d.1.2.hom = x ≫ j) ∧
      (d.1.1.hom ≫ p ≫ d.1.2.hom ≫ y = j ≫ y) := by
  intro d p j
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let X : BoundedCoh R := nativeShift31 (object (s.entryCok Q.down)) 1
  have h : d.1.1.hom ≫ p ≫ d.1.2.hom = j := d.2.2
  constructor
  · exact congrArg (fun f : L.obj C ⟶ L.obj X => x ≫ f) h
  · calc
      _ = (d.1.1.hom ≫ p ≫ d.1.2.hom) ≫ y := by simp only [Category.assoc]
      _ = _ := congrArg (fun f : L.obj C ⟶ L.obj X => f ≫ y) h

#print axioms literalFixedStableRowsQPerfDiagram21
#print axioms literalFixedStableRows_qPerfBivariantPositive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
