import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerRetraction21

/-! Exact readback of the original positive right projection on the
same supplied W. Cancel the literal CW marked shift and the same
third-object comparison, without replacing W or adding geometric Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
universe u v w

private theorem readbackSamePositiveRightProjection21
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O) {C W Y A : O}
    (a : L.Hom C W 0) (aInv : L.Hom W C 0) (b : L.Hom W Y 0)
    (u : L.Hom Y A 1) (v : L.Hom A Y (-1)) (δ : L.Hom C A 1)
    (hs : L.comp (neg_add_cancel (1:ℤ)) v u = L.ident Y)
    (ha : L.comp (zero_add (0:ℤ)) a aInv = L.ident W)
    (hδ : L.comp (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) u b) a = δ) :
    L.comp (zero_add (0:ℤ)) (L.comp (neg_add_cancel (1:ℤ)) v δ) aInv = b := by
  have hb : L.comp (neg_add_cancel (1:ℤ)) v (L.comp (add_zero (1:ℤ)) u b) = b := by
    calc
      _ = L.comp (zero_add (0:ℤ)) (L.comp (neg_add_cancel (1:ℤ)) v u) b :=
        (L.reassocH (neg_add_cancel (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
          (neg_add_cancel (1:ℤ)) v u b).symm
      _ = L.comp (zero_add (0:ℤ)) (L.ident Y) b :=
        congrArg (fun x : L.Hom Y Y 0 => L.comp (zero_add (0:ℤ)) x b) hs
      _ = _ := (Table.unitH b).1
  have hC : L.comp (neg_add_cancel (1:ℤ)) v δ = L.comp (zero_add (0:ℤ)) b a := by
    calc
      _ = L.comp (neg_add_cancel (1:ℤ)) v (L.comp (add_zero (1:ℤ))
          (L.comp (add_zero (1:ℤ)) u b) a) :=
        congrArg (fun x : L.Hom C A 1 => L.comp (neg_add_cancel (1:ℤ)) v x) hδ.symm
      _ = L.comp (zero_add (0:ℤ))
          (L.comp (neg_add_cancel (1:ℤ)) v (L.comp (add_zero (1:ℤ)) u b)) a :=
        (L.reassocH (neg_add_cancel (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
          (neg_add_cancel (1:ℤ)) v (L.comp (add_zero (1:ℤ)) u b) a).symm
      _ = _ := congrArg (fun x : L.Hom W Y 0 => L.comp (zero_add (0:ℤ)) x a) hb
  calc
    _ = L.comp (zero_add (0:ℤ)) (L.comp (zero_add (0:ℤ)) b a) aInv :=
      congrArg (fun x : L.Hom C Y 0 => L.comp (zero_add (0:ℤ)) x aInv) hC
    _ = L.comp (zero_add (0:ℤ)) b (L.comp (zero_add (0:ℤ)) a aInv) :=
      L.reassocH (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)) b a aInv
    _ = L.comp (zero_add (0:ℤ)) b (L.ident W) :=
      congrArg (fun x : L.Hom W W 0 => L.comp (zero_add (0:ℤ)) b x) ha
    _ = _ := (Table.unitH b).2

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
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "A₁" => nativeShift31 A₀ 1

theorem literalFixedStableRows_actualThetaPositiveProjectionReadback21 [Module.Projective R J'.M] :
    let G := (Th)
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let aInv : (SY).Hom W₀ C₀ 0 := d.1.inv
    let b : (SY).Hom W₀ A₁ 0 := G.map p ≫ d.2.hom
    let v : (SY).Hom A₀ A₁ (-1) := actualCWFixedPositiveShiftRetractionSmall21 k s hCW A₀
    let δ : (SY).Hom C₀ A₀ 1 := actualCWSmallFixedConeConnectingClass21 k s hCW f
    (SY).comp (zero_add (0:ℤ)) ((SY).comp (neg_add_cancel (1:ℤ)) v δ) aInv = b := by
  let f : A₀ ⟶ B₀ :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (SY).Hom C₀ W₀ 0 := d.1.hom
  let aInv : (SY).Hom W₀ C₀ 0 := d.1.inv
  let b : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ d.2.hom
  let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
  let v : (SY).Hom A₀ A₁ (-1) := actualCWFixedPositiveShiftRetractionSmall21 k s hCW A₀
  let δ : (SY).Hom C₀ A₀ 1 := actualCWSmallFixedConeConnectingClass21 k s hCW f
  have hs : (SY).comp (neg_add_cancel (1:ℤ)) v u = (SY).ident A₁ :=
    actualCWFixedPositiveShiftRetraction_leftSmall21 k s hCW A₀
  have ha : (SY).comp (zero_add (0:ℤ)) a aInv = (SY).ident W₀ := d.1.inv_hom_id
  have hδ : (SY).comp (add_zero (1:ℤ)) ((SY).comp (add_zero (1:ℤ)) u b) a = δ :=
    literalFixedStableRows_actualThetaConnectingPositiveSmall21 k s hCW J' W S' top bot g b' hl hr
  exact readbackSamePositiveRightProjection21 (SY) a aInv b u v δ hs ha hδ

#print axioms literalFixedStableRows_actualThetaPositiveProjectionReadback21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
