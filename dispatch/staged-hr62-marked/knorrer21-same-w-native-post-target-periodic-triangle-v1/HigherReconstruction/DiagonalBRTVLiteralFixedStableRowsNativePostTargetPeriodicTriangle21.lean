import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativePostTargetConnecting21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualSmallCWInclusion21
import HigherReconstruction.DiagonalBRTVCWOriginalSmallRawConeFirstClass31
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21

/-! The same represented native Test on the original supplied W supplies
all six exactness laws with its exact first, left, and signed right arrows.
The Dist is only the Test-defined Dist of the actual small SY table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
universe u v

private theorem postTargetInclusionOfExactHZeroIso21
    {k : Type u} [Field k] {S : Type v} {L : Table.{u,u,v} k S}
    {X Y Z V : S} (c : L.Test X Y Z)
    (e : (⟨Z⟩ : Table.OriginalHZeroObj31 L) ≅ ⟨V⟩) :
    Table.degreeZero (c.postTarget31 (Table.originalHZeroIsoExactMatch31 L e).f).i =
      L.comp (zero_add (0:ℤ)) e.hom (Table.degreeZero c.i) := by
  let z := (Table.originalHZeroIsoExactMatch31 L e).f
  have hz : Table.degreeZero z = e.hom := Table.originalHZeroIsoExactMatch_f31 L e
  exact (L.comp_cls (zero_add (0:ℤ)) z c.i).symm.trans
    (congrArg (fun w : L.Hom Z V 0 => L.comp (zero_add (0:ℤ)) w (Table.degreeZero c.i)) hz)

private theorem periodicTriangleWithSameTestReads21
    {k : Type u} [Field k] {S : Type v} {L : Table.{u,u,v} k S}
    {X Y V : S} (c : L.Test X Y V) (hc : c.represents)
    (f : L.Hom X Y 0) (i : L.Hom Y V 0) (d : L.Hom V X (0+1))
    (hf : Table.degreeZero c.f = f) (hi : Table.degreeZero c.i = i)
    (hd : actualNativeTestConnectingClass31 c hc = d) :
    (actualNativeTestPeriodicCat31 L).Triangle
      (actualNativeTestPeriodicGrade31 L X Y 0 f).val
      (actualNativeTestPeriodicGrade31 L Y V 0 i).val
      (actualNativeTestPeriodicGrade31 L V X (0+1) d).val := by
  subst f
  subst i
  subst d
  exact nativeTestPeriodicTriangle21 c hc

variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
variable {Q T : Z2.Label F} (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "SY" => actualSYTable31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "A₀" => object (s.entryCok Q.down)
local notation "B₀" => object (s.entryCok T.down)
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "A₁" => nativeShift31 A₀ 1

theorem literalFixedStableRows_nativePostTargetPeriodicTriangle21 [Module.Projective R J'.M] :
    let tw := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let i : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let e := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let a : (SY).Hom A₀ B₀ 0 := (Th).map f
    let b : (SY).Hom B₀ W₀ 0 := (Th).map i
    let q : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ e.2.hom
    let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
    let d : (SY).Hom W₀ A₀ (0+1) := (SY).comp (add_zero (1:ℤ)) u q
    Table.degreeZero tw.val.f = a ∧
      Table.degreeZero tw.val.i = b ∧
      actualNativeTestConnectingClass31 tw.val tw.property = d ∧
      (actualNativeTestPeriodicCat31 (SY)).Triangle
        (actualNativeTestPeriodicGrade31 (SY) A₀ B₀ 0 a).val
        (actualNativeTestPeriodicGrade31 (SY) B₀ W₀ 0 b).val
        (actualNativeTestPeriodicGrade31 (SY) W₀ A₀ (0+1) d).val := by
  let tw := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let i : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let c : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let e := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (SY).Hom A₀ B₀ 0 := (Th).map f
  let b : (SY).Hom B₀ W₀ 0 := (Th).map i
  let q : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ e.2.hom
  let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
  let d : (SY).Hom W₀ A₀ (0+1) := (SY).comp (add_zero (1:ℤ)) u q
  have hf : Table.degreeZero tw.val.f = a :=
    actualCWSmallRawConeFirstClass_eq_theta31 k s hCW f
  have hpost : Table.degreeZero tw.val.i =
      (SY).comp (zero_add (0:ℤ)) e.1.hom (Table.degreeZero c.i) :=
    postTargetInclusionOfExactHZeroIso21 c e.1
  have hlft : (SY).comp (zero_add (0:ℤ)) e.1.hom (Table.degreeZero c.i) = b :=
    literalFixedStableRows_actualSmallCWInclusion21 k s hCW J' W S' top bot g b' hl hr
  have hi : Table.degreeZero tw.val.i = b := hpost.trans hlft
  have hd : actualNativeTestConnectingClass31 tw.val tw.property = d :=
    literalFixedStableRows_nativePostTargetConnecting21 k s hCW J' W S' top bot g b' hl hr
  exact ⟨hf,hi,hd,periodicTriangleWithSameTestReads21 tw.val tw.property a b d hf hi hd⟩

#print axioms literalFixedStableRows_nativePostTargetPeriodicTriangle21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
