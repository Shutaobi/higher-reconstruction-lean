import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingQAc21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfThird21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeSignedSourceProjection21

/-! Exact right comparison on the supplied stable-Coker rows after qPerf.
Use the same qAc top connecting roof and its actual signed shift; its
transport to the plain Cone(g) has the raw minus sign. No additivity
of qPerf, new suspension choice, or geometric Dist is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u v w

private theorem literalFixedStableRowsRightRoofCompose21
    {D : Type v} [Category.{w} D] {E B W J S A : D}
    (u : E ≅ B) (π : E ⟶ W) (v : E ⟶ J) (p : W ⟶ S) (ε : J ⟶ S)
    (j : J ⟶ A) (m : B ⟶ A) (ρ : B ⟶ W) (δ : S ⟶ A)
    (hRoof : u.hom ≫ ρ = π) (hRight : π ≫ p = v ≫ ε)
    (hSign : v ≫ j = u.hom ≫ m) (hδ : ε ≫ δ = j) :
    ρ ≫ p ≫ δ = m := by
  have h : u.hom ≫ (ρ ≫ p ≫ δ) = u.hom ≫ m := by
    calc
      _ = (u.hom ≫ ρ) ≫ (p ≫ δ) := (Category.assoc _ _ _).symm
      _ = π ≫ p ≫ δ := by rw [hRoof]
      _ = (π ≫ p) ≫ δ := (Category.assoc _ _ _).symm
      _ = (v ≫ ε) ≫ δ := by rw [hRight]
      _ = v ≫ (ε ≫ δ) := Category.assoc _ _ _
      _ = v ≫ j := by rw [hδ]
      _ = _ := hSign
  calc
    _ = u.inv ≫ (u.hom ≫ (ρ ≫ p ≫ δ)) := by
      symm
      rw [← Category.assoc, u.inv_hom_id, Category.id_comp]
    _ = u.inv ≫ (u.hom ≫ m) := congrArg (fun x : E ⟶ A => u.inv ≫ x) h
    _ = _ := by rw [← Category.assoc, u.inv_hom_id, Category.id_comp]

variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedStableRows_qPerfRightSign21 [Module.Projective R J'.M] :
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom ≫
      (qAc R ⋙ qPerf31 R).map
        (show object W ⟶ object S' from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p) ≫
      (qPerf31 R).map (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1 =
        (qAc R ⋙ qPerf31 R).map
          (ordinaryStalkConeNegativeSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) := by
  let A := s.entryCok Q.down
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top g
  let B : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=s.entryCok T.down) g
  let J : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J') top.i
  let A₁ : BoundedCoh R := nativeShift31 (object A) 1
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let u : E ⟶ B := literalJointStalkConeCompare21 s J' S' top g
  let v : E ⟶ J := literalJointStalkConeRightCompare21 s J' S' top g
  let π : E ⟶ object W := literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr
  let p : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let ε : J ⟶ object S' := literalFixedStableRowsTopStalkProjection21 s J' S' top
  let j : J ⟶ A₁ := literalFixedStableRowsTopSourceProjection21 s J' S' top
  let m : B ⟶ A₁ := ordinaryStalkConeNegativeSourceProjection21 (A:=A) (B:=s.entryCok T.down) g
  let ρ : L.obj B ⟶ L.obj (object W) :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom
  let δ₀ : (qAc R).obj (object S') ⟶ (qAc R).obj A₁ :=
    (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1
  let δ : L.obj (object S') ⟶ L.obj A₁ := (qPerf31 R).map δ₀
  have hRoof : L.map u ≫ ρ = L.map π :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).2
  have hRight₀ : π ≫ p = v ≫ ε :=
    literalFixedStableRowsJointToW_rightProjection21 s J' W S' top bot g b' hl hr
  have hSign₀ : v ≫ j = u ≫ m :=
    literalJointStalkCone_signedSourceProjection21 s J' S' top g
  have hδ₀ : (qAc R).map ε ≫ δ₀ = (qAc R).map j :=
    (literalFixedStableRowsTopConnectingQAc21 s J' S' top).2
  have hRight : L.map π ≫ L.map p = L.map v ≫ L.map ε := by
    calc
      _ = L.map (π ≫ p) := (Functor.map_comp L π p).symm
      _ = L.map (v ≫ ε) :=
        congrArg (fun f : E ⟶ object S' => L.map f) hRight₀
      _ = _ := Functor.map_comp L v ε
  have hSign : L.map v ≫ L.map j = L.map u ≫ L.map m := by
    calc
      _ = L.map (v ≫ j) := (Functor.map_comp L v j).symm
      _ = L.map (u ≫ m) :=
        congrArg (fun f : E ⟶ A₁ => L.map f) hSign₀
      _ = _ := Functor.map_comp L u m
  have hδ : L.map ε ≫ δ = L.map j := by
    change (qPerf31 R).map ((qAc R).map ε) ≫ (qPerf31 R).map δ₀ =
      (qPerf31 R).map ((qAc R).map j)
    calc
      _ = (qPerf31 R).map ((qAc R).map ε ≫ δ₀) :=
        (Functor.map_comp (qPerf31 R) ((qAc R).map ε) δ₀).symm
      _ = _ := congrArg
        (fun f : (qAc R).obj J ⟶ (qAc R).obj A₁ => (qPerf31 R).map f) hδ₀
  letI : IsIso (L.map u) :=
    literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J' S' top g
  let e : L.obj E ≅ L.obj B := asIso (L.map u)
  change ρ ≫ L.map p ≫ δ = L.map m
  exact literalFixedStableRowsRightRoofCompose21 e
    (L.map π) (L.map v) (L.map p) (L.map ε) (L.map j) (L.map m) ρ δ
    hRoof hRight hSign hδ

#print axioms literalFixedStableRows_qPerfRightSign21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
