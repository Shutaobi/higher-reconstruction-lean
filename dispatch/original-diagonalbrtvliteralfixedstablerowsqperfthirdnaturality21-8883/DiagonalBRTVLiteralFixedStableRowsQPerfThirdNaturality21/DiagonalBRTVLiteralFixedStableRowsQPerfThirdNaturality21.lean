import HigherReconstruction.DiagonalBRTVLiteralJointConeFixedHeadThirdRead21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfThird21

/-! The original non-arbitrary m is read by the actual qPerf roofs,
with the same g in both denominators. Only the existing perfect
denominator U is cancelled; no assumption on u being a quasi map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J J' Z W S S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J.M S.M)
variable (top' : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M Z.M S.M)
variable (bot' : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable (b : J.M →ₗ[R] Z.M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b (top.i x)) (hr : ∀ z, bot.p (b z) = top.p z)
variable (hl' : ∀ x, bot'.i (g x) = b' (top'.i x)) (hr' : ∀ z, bot'.p (b' z) = top'.p z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedStableRows_qPerfThird_natural21 [Module.Projective R J.M] [Module.Projective R J'.M]
    (v : J.M →ₗ[R] J'.M) (hv : ∀ x, v (top.i x) = top'.i x)
    (m : Z.M →ₗ[R] W.M) (hi : ∀ y, m (bot.i y) = bot'.i y)
    (hb : ∀ z, m (b z) = b' (v z)) :
    (literalFixedStableRowsQPerfThirdIso21 s J Z S top bot g b hl hr).1.hom ≫
      (qAc R ⋙ qPerf31 R).map
        (show object Z ⟶ object W from SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m) =
      (literalFixedStableRowsQPerfThirdIso21 s J' W S' top' bot' g b' hl' hr').1.hom := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=B) g
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J S top g
  let E' : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top' g
  let K : E ⟶ E' := literalJointConeFixedHeadMiddleMap21 s J J' S S' top top' g v hv
  let U : E ⟶ C := literalJointStalkConeCompare21 s J S top g
  let U' : E' ⟶ C := literalJointStalkConeCompare21 s J' S' top' g
  let π : E ⟶ object Z := literalFixedStableRowsJointToW21 s J Z S top bot g b hl hr
  let π' : E' ⟶ object W := literalFixedStableRowsJointToW21 s J' W S' top' bot' g b' hl' hr'
  let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
  let ρ := (literalFixedStableRowsQPerfThirdIso21 s J Z S top bot g b hl hr).1
  let ρ' := (literalFixedStableRowsQPerfThirdIso21 s J' W S' top' bot' g b' hl' hr').1
  have hU : K ≫ U' = U := literalJointConeFixedHeadMiddleMap_roof21 s J J' S S' top top' g v hv
  have hπ : K ≫ π' = π ≫ μ :=
    literalJointConeFixedHeadMiddleMap_thirdRead21 s J J' Z W S S' top top' bot bot' g b b' hl hr hl' hr'
      v hv m hi hb
  have hρ : L.map U ≫ ρ.hom = L.map π :=
    (literalFixedStableRowsQPerfThirdIso21 s J Z S top bot g b hl hr).2
  have hρ' : L.map U' ≫ ρ'.hom = L.map π' :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top' bot' g b' hl' hr').2
  letI : IsIso (L.map U) := literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J S top g
  change ρ.hom ≫ L.map μ = ρ'.hom
  apply (cancel_epi (L.map U)).mp
  calc
    _ = (L.map U ≫ ρ.hom) ≫ L.map μ := (Category.assoc _ _ _).symm
    _ = L.map π ≫ L.map μ := by rw [hρ]
    _ = L.map (π ≫ μ) := (Functor.map_comp L π μ).symm
    _ = L.map (K ≫ π') := by rw [hπ]
    _ = L.map K ≫ L.map π' := Functor.map_comp L K π'
    _ = L.map K ≫ L.map U' ≫ ρ'.hom := by rw [hρ']
    _ = L.map (K ≫ U') ≫ ρ'.hom := by rw [Functor.map_comp L K U', Category.assoc]
    _ = _ := by rw [hU]

#print axioms literalFixedStableRows_qPerfThird_natural21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
