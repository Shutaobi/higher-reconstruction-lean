import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeWordRoof21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeLocalizedRoof21
import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31

/-! Read the existing same-object qPerf roof using the explicitly
constructed closed native Word, rather than choosing a representative
of a transported class in a different dg category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh BoundedQuotient SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable [Module.Projective R J'.M]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

local notation "Kₚ" => nativePerfectK31 R

theorem literalJointStalkConeWordRoof_class21 :
    (wordImageAfterPerf31 (R:=R) k).map
        (literalJointStalkConeLocalizedRoof21 s (Q:=Q) (T:=T) J' S' top g) =
      wordHZeroClass31 k Kₚ (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g)
        (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i)
        (literalJointStalkConeWordRoofCycle21 s (Q:=Q) (T:=T) J' S' top g) := by
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let C' := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let V : E ⟶ C' := literalJointStalkConeRightCompare21 s (Q:=Q) (T:=T) J' S' top g
  let D : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let W := wordImageAfterPerf31 (R:=R) k
  let u := literalJointStalkConeWordInverseCycle21 s (Q:=Q) (T:=T) J' S' top g
  let v := BoundedQuotient.ofChain (A:=E) (B:=C') V
  let j : W.obj (D.obj C) ⟶ W.obj (D.obj E) := wordHZeroClass31 k Kₚ C E u
  letI : IsIso (D.map U) :=
    literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J' S' top g
  have hU : W.map (D.map U) = wordHZeroChain31 k Kₚ U := wordImageAfterPerf_map_native31 k U
  have hV : W.map (D.map V) = wordHZeroChain31 k Kₚ V := wordImageAfterPerf_map_native31 k V
  have h₀ : W.map (inv (D.map U)) ≫ W.map (D.map U) = 𝟙 (W.obj (D.obj C)) := by
    rw [← Functor.map_comp, IsIso.inv_hom_id, Functor.map_id]
  have h₁ : j ≫ W.map (D.map U) = 𝟙 (W.obj (D.obj C)) := by
    rw [hU]
    exact literalJointStalkConeWordInverse_right21 s (Q:=Q) (T:=T) J' S' top g
  have hInv : W.map (inv (D.map U)) = j :=
    (cancel_mono (W.map (D.map U))).mp (h₀.trans h₁.symm)
  change W.map (inv (D.map U) ≫ D.map V) = _
  calc
    _ = W.map (inv (D.map U)) ≫ W.map (D.map V) := Functor.map_comp W _ _
    _ = j ≫ wordHZeroChain31 k Kₚ V :=
      congrArg₂ (fun (h : W.obj (D.obj C) ⟶ W.obj (D.obj E))
        (f : W.obj (D.obj E) ⟶ W.obj (D.obj C')) => h ≫ f) hInv hV
    _ = _ := wordHZeroComp31_class k Kₚ C E C' (wordZeroCycle31 k Kₚ v.val v.property) u

#print axioms literalJointStalkConeWordRoof_class21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
