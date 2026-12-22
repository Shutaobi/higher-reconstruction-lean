import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveLifted21

/-! Descend the already verified same-W lifted connecting equation by
the exact per-Hom inverse of the literal universe lift. The original
positive shift marker and the original small Test connector are read
from the already fixed lifted classes; no other triangle is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31)
universe u v w

private theorem downSameLiftedPositiveMarkerProduct21
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {C W Y A : O}
    (a : L.Hom C W 0) (b : L.Hom W Y 0)
    (uUp : (liftTable L).Hom Y A 1) (δUp : (liftTable L).Hom C A 1)
    (h : (liftTable L).comp (add_zero (1:ℤ))
      ((liftTable L).comp (add_zero (1:ℤ)) uUp
        (liftHGradeEquiv31 (L.hom W Y) 0 b)) (liftHGradeEquiv31 (L.hom C W) 0 a) = δUp) :
    let u := (liftHGradeEquiv31 (L.hom Y A) 1).symm uUp
    let δ := (liftHGradeEquiv31 (L.hom C A) 1).symm δUp
    L.comp (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) u b) a = δ := by
  let M := liftTable L
  let U := liftHGradeEquiv31 (L.hom Y A) 1
  let E := liftHGradeEquiv31 (L.hom C A) 1
  let u := U.symm uUp
  let aUp : M.Hom C W 0 := liftHGradeEquiv31 (L.hom C W) 0 a
  let bUp : M.Hom W Y 0 := liftHGradeEquiv31 (L.hom W Y) 0 b
  have hi : liftHGradeEquiv31 (L.hom W A) 1 (L.comp (add_zero (1:ℤ)) u b) =
      M.comp (add_zero (1:ℤ)) uUp bUp :=
    (liftHGrade_comp31 L (add_zero (1:ℤ)) u b).trans
      (congrArg (fun x : M.Hom Y A 1 => M.comp (add_zero (1:ℤ)) x bUp)
        (U.apply_symm_apply uUp))
  have ho : E (L.comp (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) u b) a) =
      M.comp (add_zero (1:ℤ)) (M.comp (add_zero (1:ℤ)) uUp bUp) aUp :=
    (liftHGrade_comp31 L (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) u b) a).trans
      (congrArg (fun x : M.Hom W A 1 => M.comp (add_zero (1:ℤ)) x aUp) hi)
  exact E.injective (ho.trans (h.trans (E.apply_symm_apply δUp).symm))

variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "SY" => actualSYTable31 k (R:=R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

def actualCWFixedPositiveShiftMarkerSmall21 (A : BoundedCoh R) :
    (SY).Hom (nativeShift31 A 1) A 1 :=
  (liftHGradeEquiv31 ((SY).hom (nativeShift31 A 1) A) 1).symm
    (actualCWFixedPositiveShiftMarkerLift21 k s hCW A)

def actualCWSmallFixedConeConnectingClass21 {A B : BoundedCoh R} (g : A ⟶ B) :
    (SY).Hom (chainCone31 g) A 1 :=
  (liftHGradeEquiv31 ((SY).hom (chainCone31 g) A) 1).symm
    (actualCWSmallFixedConeConnectingLift21 k s hCW g)

theorem actualCWSmallFixedConeConnectingClass_eq_test21 {A B : BoundedCoh R} (g : A ⟶ B) :
    let X := chainCone31 g
    let t : (SY).Test A B X := actualCWSmallRawConeTest31 k s hCW g
    let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW g
    let δ : (SY).Hom X A 1 :=
      actualNativeTestConnectingClass31 (L:=(SY)) (X:=A) (Y:=B) (Z:=X) t ht
    actualCWSmallFixedConeConnectingClass21 k s hCW g = δ := by
  let X := chainCone31 g
  let t : (SY).Test A B X := actualCWSmallRawConeTest31 k s hCW g
  let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW g
  let δ : (SY).Hom X A 1 :=
    actualNativeTestConnectingClass31 (L:=(SY)) (X:=A) (Y:=B) (Z:=X) t ht
  exact (liftHGradeEquiv31 ((SY).hom X A) 1).symm_apply_apply δ

variable {Q T : Z2.Label F} (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "A₀" => object (s.entryCok Q.down)
local notation "B₀" => object (s.entryCok T.down)
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "A₁" => nativeShift31 A₀ 1

theorem literalFixedStableRows_actualThetaConnectingPositiveSmall21 [Module.Projective R J'.M] :
    let G := (Th)
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let a : (SY).Hom C₀ W₀ 0 := d.1.hom
    let b : (SY).Hom W₀ A₁ 0 := G.map p ≫ d.2.hom
    let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
    let δW : (SY).Hom W₀ A₀ 1 := (SY).comp (add_zero (1:ℤ)) u b
    let δ : (SY).Hom C₀ A₀ 1 := actualCWSmallFixedConeConnectingClass21 k s hCW f
    (SY).comp (add_zero (1:ℤ)) δW a = δ := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (SY).Hom C₀ W₀ 0 := d.1.hom
  let b : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ d.2.hom
  let uUp : (SYup).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A₀
  let δUp : (SYup).Hom C₀ A₀ 1 := actualCWSmallFixedConeConnectingLift21 k s hCW f
  exact downSameLiftedPositiveMarkerProduct21 (SY) a b uUp δUp
    (literalFixedStableRows_actualThetaConnectingPositiveLifted21 k s hCW J' W S' top bot g b' hl hr)

#print axioms actualCWSmallFixedConeConnectingClass_eq_test21
#print axioms literalFixedStableRows_actualThetaConnectingPositiveSmall21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
