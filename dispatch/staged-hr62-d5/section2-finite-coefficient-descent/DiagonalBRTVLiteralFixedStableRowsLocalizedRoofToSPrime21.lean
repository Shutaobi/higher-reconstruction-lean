import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeLocalizedRoof21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfRightSign21

/-! Compare the exact localized joint-to-top-cone roof with the
existing fixed W row, before the connecting map. Both routes land
at the same S'[0]. The top stalk projection is the old epsilon,
not a new isomorphism or a replacement of W. -/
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

theorem literalFixedStableRowsLocalizedRoof_toSPrime21 [Module.Projective R J'.M] :
    literalJointStalkConeLocalizedRoof21 s (Q:=Q) (T:=T) J' S' top g ≫
        (qAc R ⋙ qPerf31 R).map (literalFixedStableRowsTopStalkProjection21 s (Q:=Q) J' S' top) =
      (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom ≫
        (qAc R ⋙ qPerf31 R).map
          (show object W ⟶ object S' from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p) := by
  let A := s.entryCok Q.down
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top g
  let C₁ : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=s.entryCok T.down) g
  let C₂ : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J') top.i
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let U : E ⟶ C₁ := literalJointStalkConeCompare21 s J' S' top g
  let V : E ⟶ C₂ := literalJointStalkConeRightCompare21 s J' S' top g
  let π : E ⟶ object W := literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr
  let p : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let ε : C₂ ⟶ object S' := literalFixedStableRowsTopStalkProjection21 s J' S' top
  let ρ : L.obj C₁ ⟶ L.obj (object W) :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom
  let η : L.obj C₁ ⟶ L.obj C₂ := literalJointStalkConeLocalizedRoof21 s (Q:=Q) (T:=T) J' S' top g
  letI : IsIso (L.map U) := literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J' S' top g
  have hW : L.map U ≫ ρ = L.map π :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).2
  have hTop : L.map U ≫ η = L.map V := by
    change L.map U ≫ (inv (L.map U) ≫ L.map V) = L.map V
    rw [← Category.assoc,IsIso.hom_inv_id,Category.id_comp]
  have hRaw : π ≫ p = V ≫ ε :=
    literalFixedStableRowsJointToW_rightProjection21 s J' W S' top bot g b' hl hr
  have hMap : L.map π ≫ L.map p = L.map V ≫ L.map ε := by
    calc
      _ = L.map (π ≫ p) := (Functor.map_comp L π p).symm
      _ = L.map (V ≫ ε) := congrArg (fun f : E ⟶ object S' => L.map f) hRaw
      _ = _ := Functor.map_comp L V ε
  have h : L.map U ≫ (η ≫ L.map ε) = L.map U ≫ (ρ ≫ L.map p) := by
    calc
      _ = (L.map U ≫ η) ≫ L.map ε := (Category.assoc _ _ _).symm
      _ = L.map V ≫ L.map ε :=
        congrArg (fun f : L.obj E ⟶ L.obj C₂ => f ≫ L.map ε) hTop
      _ = L.map π ≫ L.map p := hMap.symm
      _ = (L.map U ≫ ρ) ≫ L.map p :=
        congrArg (fun f : L.obj E ⟶ L.obj (object W) => f ≫ L.map p) hW.symm
      _ = _ := Category.assoc _ _ _
  change η ≫ L.map ε = ρ ≫ L.map p
  calc
    _ = inv (L.map U) ≫ (L.map U ≫ (η ≫ L.map ε)) := by
      symm
      rw [← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
    _ = inv (L.map U) ≫ (L.map U ≫ (ρ ≫ L.map p)) :=
      congrArg (fun f : L.obj E ⟶ L.obj (object S') => inv (L.map U) ≫ f) h
    _ = _ := by rw [← Category.assoc,IsIso.inv_hom_id,Category.id_comp]

#print axioms literalFixedStableRowsLocalizedRoof_toSPrime21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
