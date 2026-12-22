import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfPositiveRight21
import HigherReconstruction.DiagonalBRTVNativeQPerfShiftOne31
import HigherReconstruction.DiagonalBRTVLiteralStalkConeShiftOnePositiveSource21

/-! The shifted right leg for the same supplied W, with the original
projective top row, original bottom projection and actual cone iso.
Naturality of the native double-quotient shift factor keeps the sign
of the source slot. This is an ordinary categorical equation only. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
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

local notation "Acoh" => s.entryCok Q.down
local notation "Bcoh" => s.entryCok T.down
local notation "L" => (qAc R ⋙ qPerf31 R)
local notation "Sh" => nativeShiftBoundedFunctor31 R 1
local notation "U₂" => actualNativeQPerfShiftOne31 R

theorem literalFixedStableRows_shiftOneQPerfRightPositive21 [Module.Projective R J'.M] :
    let f : object Acoh ⟶ object Bcoh := SYStalk.StalkComplex.morphism (M:=Acoh) (N:=Bcoh) g
    let C : BoundedCoh R := ordinaryStalkCone31 (M:=Acoh) (N:=Bcoh) g
    let X : BoundedCoh R := nativeShift31 (object Acoh) 1
    let e := actualNativeDoubleQuotientShiftOneFacIso31 R
    let eC := actualNativeDoubleQuotientShiftOneConeIso31 f
    let rho : (L).obj C ⟶ (L).obj (object W) :=
      (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom
    let p : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let sigma : (L).obj (object S') ⟶ (L).obj X :=
      (literalFixedStableRowsPositiveSuspensionIso21 s J' S' top).hom
    let j : chainCone31 ((Sh).map f) ⟶ (Sh).obj X :=
      actualNativeChainConeSourceProjection31 ((Sh).map f)
    let n : X ⟶ X := (literalStalkShiftOneNegIso21 Acoh).hom
    eC.inv ≫ (U₂).map (rho ≫ (L).map p ≫ sigma) ≫ e.hom.app X =
      (L).map (j ≫ (Sh).map n) := by
  let f : object Acoh ⟶ object Bcoh := SYStalk.StalkComplex.morphism (M:=Acoh) (N:=Bcoh) g
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=Acoh) (N:=Bcoh) g
  let X : BoundedCoh R := nativeShift31 (object Acoh) 1
  let D : BoundedCoh R := chainCone31 ((Sh).map f)
  let e := actualNativeDoubleQuotientShiftOneFacIso31 R
  let eC : (U₂).obj ((L).obj C) ≅ (L).obj D := actualNativeDoubleQuotientShiftOneConeIso31 f
  let rho : (L).obj C ⟶ (L).obj (object W) :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1.hom
  let p : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let sigma : (L).obj (object S') ⟶ (L).obj X :=
    (literalFixedStableRowsPositiveSuspensionIso21 s J' S' top).hom
  let kappa : D ⟶ (Sh).obj C := (actualNativeChainConeShiftIso31 f 1).hom
  let p0 : C ⟶ X := ordinaryStalkConePositiveSourceProjection21 (A:=Acoh) (B:=Bcoh) g
  let j : D ⟶ (Sh).obj X := actualNativeChainConeSourceProjection31 ((Sh).map f)
  let n : X ⟶ X := (literalStalkShiftOneNegIso21 Acoh).hom
  let w : (L).obj C ⟶ (L).obj X := rho ≫ (L).map p ≫ sigma
  have hw : w = (L).map p0 := literalFixedStableRows_qPerfRightPositive21 s J' W S' top bot g b' hl hr
  have hNat : (U₂).map ((L).map p0) ≫ e.hom.app X =
      e.hom.app C ≫ (L).map ((Sh).map p0) := e.hom.naturality p0
  have hRead : (U₂).map w ≫ e.hom.app X = e.hom.app C ≫ (L).map ((Sh).map p0) :=
    (congrArg (fun y : (L).obj C ⟶ (L).obj X => (U₂).map y ≫ e.hom.app X) hw).trans hNat
  have hCone : eC.inv = (L).map kappa ≫ e.inv.app C := rfl
  have hBack : e.inv.app C ≫ e.hom.app C = 𝟙 ((L).obj ((Sh).obj C)) :=
    (e.app C).inv_hom_id
  have hNative : kappa ≫ (Sh).map p0 = j ≫ (Sh).map n :=
    literalStalkCone_shiftOnePositiveSource21 (A:=Acoh) (B:=Bcoh) g
  change eC.inv ≫ (U₂).map w ≫ e.hom.app X = (L).map (j ≫ (Sh).map n)
  calc
    _ = eC.inv ≫ (e.hom.app C ≫ (L).map ((Sh).map p0)) :=
      congrArg (fun y : (U₂).obj ((L).obj C) ⟶ (L).obj ((Sh).obj X) => eC.inv ≫ y) hRead
    _ = (L).map kappa ≫ ((e.inv.app C ≫ e.hom.app C) ≫ (L).map ((Sh).map p0)) := by
      rw [hCone]
      simp only [Category.assoc]
    _ = (L).map kappa ≫ (L).map ((Sh).map p0) := by rw [hBack, Category.id_comp]
    _ = (L).map (kappa ≫ (Sh).map p0) := (Functor.map_comp (L) kappa ((Sh).map p0)).symm
    _ = _ := congrArg (fun y : D ⟶ (Sh).obj X => (L).map y) hNative

#print axioms literalFixedStableRows_shiftOneQPerfRightPositive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
