import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingQPerfIso21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfRightSign21

/-! Compare the same W with the plain cone's positive source projection.
Keep S' and the original top connecting roof: adjust only its sign by
the image of the literal shift involution. No geometric Dist claim. -/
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

def literalFixedStableRowsPositiveSuspensionIso21 [Module.Projective R J'.M] :
    (qAc R ⋙ qPerf31 R).obj (object S') ≅
      (qAc R ⋙ qPerf31 R).obj (nativeShift31 (object (s.entryCok Q.down)) 1) := by
  let d := (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1
  letI : IsIso ((qPerf31 R).map d) :=
    literalFixedStableRowsTopConnecting_qPerfIsIso21 s J' S' top
  exact asIso ((qPerf31 R).map d) ≪≫
    (qAc R ⋙ qPerf31 R).mapIso (literalStalkShiftOneNegIso21 (s.entryCok Q.down))

theorem literalFixedStableRows_qPerfRightPositive21 [Module.Projective R J'.M] :
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom ≫
      (qAc R ⋙ qPerf31 R).map
        (show object W ⟶ object S' from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p) ≫
      (literalFixedStableRowsPositiveSuspensionIso21 s J' S' top).hom =
        (qAc R ⋙ qPerf31 R).map
          (ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=B) g
  let X : BoundedCoh R := nativeShift31 (object A) 1
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let ρ : L.obj C ⟶ L.obj (object W) :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom
  let p : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let δ : L.obj (object S') ⟶ L.obj X :=
    (qPerf31 R).map (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1
  let n : X ⟶ X := (literalStalkShiftOneNegIso21 A).hom
  let σ : L.obj (object S') ≅ L.obj X := literalFixedStableRowsPositiveSuspensionIso21 s J' S' top
  let m : C ⟶ X := ordinaryStalkConeNegativeSourceProjection21 (A:=A) (B:=B) g
  let j : C ⟶ X := ordinaryStalkConePositiveSourceProjection21 (A:=A) (B:=B) g
  have hSigma : σ.hom = δ ≫ L.map n := rfl
  have hMinus : ρ ≫ L.map p ≫ δ = L.map m :=
    literalFixedStableRows_qPerfRightSign21 s J' W S' top bot g b' hl hr
  have hNative : m ≫ n = j := ordinaryStalkCone_negSource_signNormalize21 (A:=A) (B:=B) g
  change ρ ≫ L.map p ≫ σ.hom = L.map j
  rw [hSigma]
  calc
    _ = (ρ ≫ L.map p ≫ δ) ≫ L.map n := by simp only [Category.assoc]
    _ = L.map m ≫ L.map n := congrArg (fun f : L.obj C ⟶ L.obj X => f ≫ L.map n) hMinus
    _ = L.map (m ≫ n) := (Functor.map_comp L m n).symm
    _ = _ := congrArg (fun f : C ⟶ X => L.map f) hNative

#print axioms literalFixedStableRowsPositiveSuspensionIso21
#print axioms literalFixedStableRows_qPerfRightPositive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
