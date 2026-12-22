import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativeRoof21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeComparePerfect21

/-! The qPerf roof for the same fixed stable-Coker rows: the left
leg is the original U=(π_B,-id) and the right leg is the exact quasi
projection to the original W. Use only the already supplied
projectivity of that very J'. No new pushout, projectivity, or
distinguished-triangle premise is inferred from the other rows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory CategoryTheory.Limits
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

def literalFixedStableRowsQPerfThirdIso21 [Module.Projective R J'.M] :
    {e : (qAc R ⋙ qPerf31 R).obj
        (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g) ≅
          (qAc R ⋙ qPerf31 R).obj (object W) //
      (qAc R ⋙ qPerf31 R).map (literalJointStalkConeCompare21 s J' S' top g) ≫ e.hom =
        (qAc R ⋙ qPerf31 R).map (literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr)} := by
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top g
  let C : BoundedCoh R :=
    ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let u : E ⟶ C := literalJointStalkConeCompare21 s J' S' top g
  let p : E ⟶ object W := literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr
  letI : IsIso (L.map u) :=
    literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J' S' top g
  letI : IsIso ((qAc R).map p) := qAc_inverts (R:=R) p
    (literalFixedStableRowsJointToW_quasi21 s J' W S' top bot g b' hl hr)
  let eU : L.obj E ≅ L.obj C := asIso (L.map u)
  let eW : L.obj E ≅ L.obj (object W) := (qPerf31 R).mapIso (asIso ((qAc R).map p))
  refine ⟨eU.symm ≪≫ eW, ?_⟩
  change eU.hom ≫ (eU.inv ≫ eW.hom) = eW.hom
  rw [← Category.assoc, eU.hom_inv_id, Category.id_comp]

#print axioms literalFixedStableRowsQPerfThirdIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
