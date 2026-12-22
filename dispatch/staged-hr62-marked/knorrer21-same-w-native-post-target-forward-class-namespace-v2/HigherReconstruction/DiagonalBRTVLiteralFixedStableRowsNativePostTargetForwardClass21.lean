import HigherReconstruction.DiagonalBRTVTableTestPostTarget31
import HigherReconstruction.DiagonalBRTVHZeroIsoExactMatch31
import HigherReconstruction.DiagonalBRTVNativeTestSameFirstForwardRightSquare21
import HigherReconstruction.DiagonalBRTVCWOriginalRawConeSmallTargetConnecting31
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaIsoPair21

/-! The same-first identity-lift map to the actual post-target Test of
the fixed supplied W has exactly the cohomology class used to postcompose.
It uses the existing ordinary Θ comparison and does not assert Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
open DiagonalTriangle (mappingCone)
open DiagonalClasses (cls onCycles onH onH_cls)
universe u v w

private theorem postTargetForwardClassOfSameCycle21
    {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z V : S} (c : L.Test X Y Z) (hc : c.represents) (z : L.ZMap Z V 0) :
    Table.degreeZero (actualNativeTestSameFirstForward21 c (c.postTarget31 z) rfl hc) =
      Table.degreeZero z := by
  let x : NativeTestIdConeLift31 c := actualNativeTest_chooseIdConeLift31 c hc
  let y : L.ZMap Z Z 0 := onCycles (c.check Z) 0 x.x
  have hCheck : onH (c.check Z) 0 (cls (mappingCone (Table.post Z c.f)) 0 x.x) = L.ident Z :=
    actualNativeQuasiLift_classReadAt31 (c.check Z) (show (-1:ℤ)+1=0 by decide)
      x.x (⟨L.id Z,L.closed Z⟩ : L.ZMap Z Z 0) x.b x.eq
  have hy : Table.degreeZero y = L.ident Z :=
    (onH_cls (c.check Z) x.x).symm.trans hCheck
  have hforward : actualNativeTestSameFirstForward21 c (c.postTarget31 z) rfl hc =
      L.zcomp (zero_add (0:ℤ)) z y := by
    apply Subtype.ext
    change ((c.postTarget31 z).check Z).app 0 x.x.val =
      ((Table.post Z z).comp (c.check Z)).app 0 x.x.val
    exact c.postTarget_check31 z Z 0 x.x.val
  calc
    _ = Table.degreeZero (L.zcomp (zero_add (0:ℤ)) z y) :=
      congrArg (fun a : L.ZMap Z V 0 => Table.degreeZero a) hforward
    _ = L.comp (zero_add (0:ℤ)) (Table.degreeZero z) (Table.degreeZero y) :=
      (L.comp_cls (zero_add (0:ℤ)) z y).symm
    _ = L.comp (zero_add (0:ℤ)) (Table.degreeZero z) (L.ident Z) :=
      congrArg (fun b : L.Hom Z Z 0 => L.comp (zero_add (0:ℤ)) (Table.degreeZero z) b) hy
    _ = _ := (L.unitH (Table.degreeZero z)).2

variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
variable {Q T : Z2.Label F} (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "SY" => actualSYTable31 k (R:=R)
local notation "A₀" => object (s.entryCok Q.down)
local notation "B₀" => object (s.entryCok T.down)
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "W₀" => object W

theorem literalFixedStableRows_nativePostTargetForwardClass21 [Module.Projective R J'.M] :
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let t : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
    let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW f
    let e : (⟨C₀⟩ : Table.OriginalHZeroObj31 (SY)) ≅ ⟨W₀⟩ :=
      (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1
    let m : (SY).Match C₀ W₀ := Table.originalHZeroIsoExactMatch31 (SY) e
    let tW : (SY).Test A₀ B₀ W₀ := t.postTarget31 m.f
    Table.degreeZero (actualNativeTestSameFirstForward21 t tW rfl ht) =
      Table.degreeZero m.f := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let t : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW f
  let e : (⟨C₀⟩ : Table.OriginalHZeroObj31 (SY)) ≅ ⟨W₀⟩ :=
    (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1
  let m : (SY).Match C₀ W₀ := Table.originalHZeroIsoExactMatch31 (SY) e
  exact postTargetForwardClassOfSameCycle21 t ht m.f

#print axioms literalFixedStableRows_nativePostTargetForwardClass21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
