import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativePostTargetConnecting21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualSmallCWInclusion21
import HigherReconstruction.DiagonalBRTVCWOriginalSmallRawConeFirstClass31

/-! First and left reads, each on the exact represented Test of 9558.
Elaborate them separately from the full periodic Triangle and its grading. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
universe u v

private theorem samePostTargetLeftClass21
    {k : Type u} [Field k] {S : Type v} {L : Table.{u,u,v} k S}
    {X Y Z V : S} (c : L.Test X Y Z)
    (e : (⟨Z⟩ : Table.OriginalHZeroObj31 L) ≅ ⟨V⟩) :
    Table.degreeZero (c.postTarget31 (Table.originalHZeroIsoExactMatch31 L e).f).i =
      L.comp (zero_add (0:ℤ)) e.hom (Table.degreeZero c.i) := by
  let z := (Table.originalHZeroIsoExactMatch31 L e).f
  have h : Table.degreeZero z = e.hom := Table.originalHZeroIsoExactMatch_f31 L e
  exact (L.comp_cls (zero_add (0:ℤ)) z c.i).symm.trans
    (congrArg (fun w : L.Hom Z V 0 => L.comp (zero_add (0:ℤ)) w (Table.degreeZero c.i)) h)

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

theorem literalFixedStableRows_nativePostTargetFirst21 [Module.Projective R J'.M] :
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let t := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
    Table.degreeZero t.val.f = (Th).map f := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let c : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let t := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
  let a : (SY).Hom A₀ B₀ 0 := Table.degreeZero c.f
  have h : Table.degreeZero t.val.f = a := rfl
  exact h.trans (actualCWSmallRawConeFirstClass_eq_theta31 k s hCW f)

theorem literalFixedStableRows_nativePostTargetLeft21 [Module.Projective R J'.M] :
    let i : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
    let t := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
    Table.degreeZero t.val.i = (Th).map i := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let i : B₀ ⟶ W₀ := SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
  let c : (SY).Test A₀ B₀ C₀ := actualCWSmallRawConeTest31 k s hCW f
  let t := literalFixedStableRowsNativePostTargetTest21 k s hCW J' W S' top bot g b' hl hr
  let e : (⟨C₀⟩ : Table.OriginalHZeroObj31 (SY)) ≅ ⟨W₀⟩ :=
    (literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr).1
  let b : (SY).Hom B₀ W₀ 0 := (Th).map i
  let u : (SY).Hom B₀ W₀ 0 := (SY).comp (zero_add (0:ℤ)) e.hom (Table.degreeZero c.i)
  have h : Table.degreeZero t.val.i = u := samePostTargetLeftClass21 c e
  have hi : u = b := literalFixedStableRows_actualSmallCWInclusion21 k s hCW J' W S' top bot g b' hl hr
  exact h.trans hi

#print axioms literalFixedStableRows_nativePostTargetFirst21
#print axioms literalFixedStableRows_nativePostTargetLeft21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
