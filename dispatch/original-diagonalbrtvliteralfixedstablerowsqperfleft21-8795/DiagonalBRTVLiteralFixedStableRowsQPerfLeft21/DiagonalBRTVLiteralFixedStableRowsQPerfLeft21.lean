import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsLeftProjection21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfThird21

/-! The actual left square for the established qPerf roof. The morphism
out of B is the one original native cone inclusion; the comparison
recovers the supplied bottom inclusion into that same W. -/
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

theorem literalFixedStableRows_qPerfLeft21 [Module.Projective R J'.M] :
    (qAc R ⋙ qPerf31 R).map
        (literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) ≫
      (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom =
        (qAc R ⋙ qPerf31 R).map
          (show object (s.entryCok T.down) ⟶ object W from
            SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i) := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top g
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=B) g
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let j : object B ⟶ E := literalFixedStableRowsJointBIn21 s J' S' top g
  let u : E ⟶ C := literalJointStalkConeCompare21 s J' S' top g
  let π : E ⟶ object W := literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr
  let i : object B ⟶ C := literalOrdinaryStalkConeTargetInclusion21 (A:=A) (B:=B) g
  let iW : object B ⟶ object W := SYStalk.StalkComplex.morphism (M:=B) (N:=W) bot.i
  let ρ : L.obj C ⟶ L.obj (object W) :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom
  have hU : j ≫ u = i := literalFixedStableRowsJointBIn_toPlain21 s J' S' top g
  have hW : j ≫ π = iW := literalFixedStableRowsJointBIn_toW21 s J' W S' top bot g b' hl hr
  have hRoof : L.map u ≫ ρ = L.map π :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).2
  change L.map i ≫ ρ = L.map iW
  calc
    _ = L.map (j ≫ u) ≫ ρ :=
      congrArg (fun f : object B ⟶ C => L.map f ≫ ρ) hU.symm
    _ = (L.map j ≫ L.map u) ≫ ρ :=
      congrArg (fun f : L.obj (object B) ⟶ L.obj C => f ≫ ρ) (Functor.map_comp L j u)
    _ = L.map j ≫ (L.map u ≫ ρ) := Category.assoc _ _ _
    _ = L.map j ≫ L.map π :=
      congrArg (fun f : L.obj E ⟶ L.obj (object W) => L.map j ≫ f) hRoof
    _ = L.map (j ≫ π) := (Functor.map_comp L j π).symm
    _ = _ := congrArg (fun f : object B ⟶ object W => L.map f) hW

#print axioms literalFixedStableRows_qPerfLeft21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
