import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativePostTargetForwardClass21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveSmall21

/-! The degree-one connecting class of the exact represented native
post-target Test on the supplied W. It is read in the original small SY
table by the same positive CW marker and the same ordinary projection.
No geometric triangle, Frobenius presentation or arbitrary shift is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
universe u v w

private theorem fixedPostTargetConnectingClassOfSameForward21
    {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z V : S} (c : L.Test X Y Z) (hc : c.represents)
    (e : (⟨Z⟩ : Table.OriginalHZeroObj31 L) ≅ ⟨V⟩) (m : L.Match Z V)
    (hm : Table.degreeZero m.f = e.hom)
    (hf : Table.degreeZero (actualNativeTestSameFirstForward21 c (c.postTarget31 m.f) rfl hc) =
      Table.degreeZero m.f) (δ : L.Hom V X 1)
    (hδ : L.comp (add_zero (1:ℤ)) δ e.hom = actualNativeTestConnectingClass31 c hc) :
    let t := c.postTarget31 m.f
    let ht : t.represents := c.postTarget_represents31 m.f hc ⟨Table.degreeZero m.g,m.gf,m.fg⟩
    actualNativeTestConnectingClass31 t ht = δ := by
  let t := c.postTarget31 m.f
  let ht : t.represents := c.postTarget_represents31 m.f hc ⟨Table.degreeZero m.g,m.gf,m.fg⟩
  let a : L.Hom V X 1 := actualNativeTestConnectingClass31 t ht
  let z : L.Hom Z V 0 := Table.degreeZero (actualNativeTestSameFirstForward21 c t rfl hc)
  have hz : z = e.hom := hf.trans hm
  have hRaw : L.comp (add_zero (1:ℤ)) a z = actualNativeTestConnectingClass31 c hc :=
    actualNativeTestSameFirstForward_connecting21 c t rfl hc ht
  have hSame : L.comp (add_zero (1:ℤ)) a e.hom = L.comp (add_zero (1:ℤ)) δ e.hom :=
    (congrArg (fun q : L.Hom Z V 0 => L.comp (add_zero (1:ℤ)) a q) hz.symm).trans
      (hRaw.trans hδ.symm)
  have hInv : L.comp (zero_add (0:ℤ)) e.hom e.inv = L.ident V := e.inv_hom_id
  have readBack (f : L.Hom V X 1) :
      L.comp (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) f e.hom) e.inv = f := by
    calc
      _ = L.comp (add_zero (1:ℤ)) f (L.comp (zero_add (0:ℤ)) e.hom e.inv) :=
        L.reassocH (add_zero (1:ℤ)) (add_zero (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ)) f e.hom e.inv
      _ = L.comp (add_zero (1:ℤ)) f (L.ident V) :=
        congrArg (fun q : L.Hom V V 0 => L.comp (add_zero (1:ℤ)) f q) hInv
      _ = _ := (L.unitH f).2
  exact (readBack a).symm.trans
    ((congrArg (fun q : L.Hom Z X 1 => L.comp (add_zero (1:ℤ)) q e.inv) hSame).trans (readBack δ))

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

def literalFixedStableRowsNativePostTargetTest21 [Module.Projective R J'.M] :
    {t : (SY).Test A₀ B₀ W₀ // t.represents} := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let c : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let hc : c.represents := actualCWSmallRawConeTest_represents31 k s hCW f
  let e : (⟨C₀⟩ : Table.OriginalHZeroObj31 (SY)) ≅ ⟨W₀⟩ :=
    (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1
  let m : (SY).Match C₀ W₀ := Table.originalHZeroIsoExactMatch31 (SY) e
  exact ⟨c.postTarget31 m.f,c.postTarget_represents31 m.f hc ⟨Table.degreeZero m.g,m.gf,m.fg⟩⟩

theorem literalFixedStableRows_nativePostTargetConnecting21 [Module.Projective R J'.M] :
    let tw := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let e := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let b : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ e.2.hom
    let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
    actualNativeTestConnectingClass31 tw.val tw.property = (SY).comp (add_zero (1:ℤ)) u b := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let c : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let hc : c.represents := actualCWSmallRawConeTest_represents31 k s hCW f
  let e := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (⟨C₀⟩ : Table.OriginalHZeroObj31 (SY)) ≅ ⟨W₀⟩ := e.1
  let m : (SY).Match C₀ W₀ := Table.originalHZeroIsoExactMatch31 (SY) a
  let t : (SY).Test A₀ B₀ W₀ := c.postTarget31 m.f
  let ht : t.represents := c.postTarget_represents31 m.f hc ⟨Table.degreeZero m.g,m.gf,m.fg⟩
  let b : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ e.2.hom
  let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
  let δ : (SY).Hom W₀ A₀ 1 := (SY).comp (add_zero (1:ℤ)) u b
  have hm : Table.degreeZero m.f = a.hom := Table.originalHZeroIsoExactMatch_f31 (SY) a
  have hf : Table.degreeZero (actualNativeTestSameFirstForward21 c t rfl hc) = Table.degreeZero m.f :=
    literalFixedStableRows_nativePostTargetForwardClass21 k s hCW J' W S' top bot g b' hl hr
  have hOld : (SY).comp (add_zero (1:ℤ)) δ a.hom = actualCWSmallFixedConeConnectingClass21 k s hCW f :=
    literalFixedStableRows_actualThetaConnectingPositiveSmall21 k s hCW J' W S' top bot g b' hl hr
  have hC : actualCWSmallFixedConeConnectingClass21 k s hCW f =
      actualNativeTestConnectingClass31 c hc := actualCWSmallFixedConeConnectingClass_eq_test21 k s hCW f
  change actualNativeTestConnectingClass31 t ht = δ
  exact fixedPostTargetConnectingClassOfSameForward21 c hc a m hm hf δ (hOld.trans hC)

#print axioms literalFixedStableRowsNativePostTargetTest21
#print axioms literalFixedStableRows_nativePostTargetConnecting21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
