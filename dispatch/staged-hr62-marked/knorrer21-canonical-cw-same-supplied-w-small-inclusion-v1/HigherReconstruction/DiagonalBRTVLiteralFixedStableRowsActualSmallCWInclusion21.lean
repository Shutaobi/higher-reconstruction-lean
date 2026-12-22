import HigherReconstruction.DiagonalBRTVCWOriginalRawConeSmallTargetConnecting31
import HigherReconstruction.DiagonalBRTVCWOriginalStalkConeTargetRead21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaLeft21

/-! The other endpoint of the same supplied W comparison: the second
map of the actual small represented Test, not merely the originating
bounded cone inclusion, maps along the same alpha to Θ of the original
bottom inclusion. No geometric distinguishedness premise is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31
open DiagonalTower (Chain)
open DiagonalClasses (cls)
open SYStalk.BoundedSingularHom (thetaCycle)
universe u
variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem actualCWSmallStalkTestInclusionClass_eq_theta21 {A B : Coh R}
    (g : A.M →ₗ[R] B.M) :
    let f : object A ⟶ object B := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
    let X : BoundedCoh R := ordinaryStalkCone31 g
    let i : object B ⟶ X := literalOrdinaryStalkConeTargetInclusion21 g
    let t : (SY).Test (object A) (object B) X := actualCWSmallRawConeTest31 k s hCW f
    let a : (SY).Hom (object B) X 0 := Table.degreeZero t.i
    let b : (SY).Hom (object B) X 0 := (Th).map i
    a = b := by
  let f : object A ⟶ object B := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
  let X : BoundedCoh R := ordinaryStalkCone31 g
  let i : object B ⟶ X := literalOrdinaryStalkConeTargetInclusion21 g
  let t : (SY).Test (object A) (object B) X := actualCWSmallRawConeTest31 k s hCW f
  let c : (SY).ZMap (object B) X 0 := thetaCycle k (show Chain (object B).cochain X.cochain from i)
  have h : t.i = c := by
    apply Subtype.ext
    change (((CWa).f (object B) X).app 0 (nativeWordRawChainConeTest31 k KP f).i.val).down = c.val
    exact actualCWStalkConeTest_iSameTheta21 k s hCW g
  exact congrArg (cls ((SY).hom (object B) X) 0) h

variable {Q T : Z2.Label F} (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "A₀" => object (s.entryCok Q.down)
local notation "B₀" => object (s.entryCok T.down)
local notation "W₀" => object W
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g

theorem literalFixedStableRows_actualSmallCWInclusion21 [Module.Projective R J'.M] :
    let G := (Th)
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let j : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
    let t : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
    let x : (SY).Hom B₀ C₀ 0 := Table.degreeZero t.i
    let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let a : (SY).Hom C₀ W₀ 0 := d.1.hom
    let z : (SY).Hom B₀ W₀ 0 := G.map j
    (SY).comp (zero_add (0:ℤ)) a x = z := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let i : B₀ ⟶ C₀ :=
    literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let j : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
  let t : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let x : (SY).Hom B₀ C₀ 0 := Table.degreeZero t.i
  let y : (SY).Hom B₀ C₀ 0 := (Th).map i
  let z : (SY).Hom B₀ W₀ 0 := (Th).map j
  let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (SY).Hom C₀ W₀ 0 := d.1.hom
  have hx : x = y := actualCWSmallStalkTestInclusionClass_eq_theta21 k s hCW g
  have hy : (SY).comp (zero_add (0:ℤ)) a y = z :=
    literalFixedStableRows_actualThetaLeft21 s J' W S' top bot g b' hl hr
  exact (congrArg (fun q : (SY).Hom B₀ C₀ 0 => (SY).comp (zero_add (0:ℤ)) a q) hx).trans hy

#print axioms actualCWSmallStalkTestInclusionClass_eq_theta21
#print axioms literalFixedStableRows_actualSmallCWInclusion21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
