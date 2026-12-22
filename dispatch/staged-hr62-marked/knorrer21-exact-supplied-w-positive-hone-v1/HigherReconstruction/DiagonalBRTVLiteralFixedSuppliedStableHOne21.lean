import HigherReconstruction.DiagonalBRTVLiteralStandardClosedStableHOneConnector21
import HigherReconstruction.DiagonalBRTVStableCrossHomComposition31
import HigherReconstruction.DiagonalSelectedTwAllCM

/-! Read the native original degree-one group at the fixed supplied W.
Its actual forward and reverse stable third-point maps are m and n.
Use the same signed Coker shift, and precompose by [n]; on the native
connector the exact result is the class of beta after the original
lower projection. No geometric distinguishedness is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

universe u
private def literalSuppliedPrecompStableAddEquiv21
    {R M N P₀ : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P₀] [Module R P₀]
    (m : M →ₗ[R] N) (n : N →ₗ[R] M)
    (hM : (nulls R M M).mkQ (n.comp m) = (nulls R M M).mkQ LinearMap.id)
    (hN : (nulls R N N).mkQ (m.comp n) = (nulls R N N).mkQ LinearMap.id) :
    StableHom R M P₀ ≃+ StableHom R N P₀ := by
  let x := (nulls R M N).mkQ m
  let y := (nulls R N M).mkQ n
  let p := stableCompAfterLinear31 (P:=P₀) y
  let q := stableCompAfterLinear31 (P:=P₀) x
  have hxy : stableCompAfter31 x y = (nulls R M M).mkQ LinearMap.id :=
    (stableCompAfter_mkQ31 m n).trans hM
  have hyx : stableCompAfter31 y x = (nulls R N N).mkQ LinearMap.id :=
    (stableCompAfter_mkQ31 n m).trans hN
  refine {
    toFun := p
    invFun := q
    left_inv := ?_
    right_inv := ?_
    map_add' := map_add p }
  · intro f
    change stableCompAfter31 x (stableCompAfter31 y f) = f
    calc
      _ = stableCompAfter31 (stableCompAfter31 x y) f := (stableCompAfter_assoc31 x y f).symm
      _ = stableCompAfter31 ((nulls R M M).mkQ LinearMap.id) f :=
        congrArg (fun g : StableHom R M M => stableCompAfter31 g f) hxy
      _ = _ := stableCompAfter_id_comp31 f
  · intro f
    change stableCompAfter31 y (stableCompAfter31 x f) = f
    calc
      _ = stableCompAfter31 (stableCompAfter31 y x) f := (stableCompAfter_assoc31 y x f).symm
      _ = stableCompAfter31 ((nulls R N N).mkQ LinearMap.id) f :=
        congrArg (fun g : StableHom R N N => stableCompAfter31 g f) hyx
      _ = _ := stableCompAfter_id_comp31 f

private abbrev literalSuppliedStableOneTable21 {k I : Type u} [Field k] (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}

private abbrev literalSuppliedStableOneConeCoh21 (a : (literalSuppliedStableOneTable21 F).ZMap Q T 0) :
    Coh R :=
  s.entryCok (literalStandardConeOfClosed21 (algebraMap k (P k I)) a).down

variable (a : (literalSuppliedStableOneTable21 F).ZMap Q T 0) {d : ℕ} (W : CMObj R d)
variable (m : (literalSuppliedStableOneConeCoh21 s a).M →ₗ[R] W.val.M)
variable (n : W.val.M →ₗ[R] (literalSuppliedStableOneConeCoh21 s a).M)
variable (hZ : let Z := literalSuppliedStableOneConeCoh21 s a
    (nulls R Z.M Z.M).mkQ (n.comp m) = (nulls R Z.M Z.M).mkQ LinearMap.id)
variable (hW : (nulls R W.val.M W.val.M).mkQ (m.comp n) =
  (nulls R W.val.M W.val.M).mkQ LinearMap.id)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalFixedSuppliedStableHOneEquiv21 (aAff : Affine F) :
    (literalSuppliedStableOneTable21 F).Hom
      (literalStandardConeOfClosed21 (algebraMap k (P k I)) a) Q 1 ≃+
    StableHom R W.val.M (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M :=
  (literalCokerStableHOneEquiv31 s aAff
      (literalStandardConeOfClosed21 (algebraMap k (P k I)) a) Q).trans
    (literalSuppliedPrecompStableAddEquiv21
      (P₀:=(s.entryCok (Factor.literalSuspendFactor31 Q.down)).M) m n hZ hW)

theorem literalFixedSuppliedStableHOne_connectingRead21 (aAff : Affine F)
    (S' : CMObj R d) (bot : Slice R (s.entryCok T.down).M W.val.M S'.val.M)
    (β : S'.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (hn : (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21
      (algebraMap k (P k I)) a)).comp n = β.comp bot.p) :
    literalFixedSuppliedStableHOneEquiv21 s a W m n hZ hW aAff
      (actualNativeTestConnectingClass31
        (literalStandardTestOfClosed21 (algebraMap k (P k I)) a)
        (literalStandardTestOfClosed_represents21 (algebraMap k (P k I)) a)) =
    (nulls R W.val.M (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M).mkQ (β.comp bot.p) := by
  let C := literalStandardConeOfClosed21 (algebraMap k (P k I)) a
  let Z := literalSuppliedStableOneConeCoh21 s a
  let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let δ : (literalSuppliedStableOneTable21 F).Hom C Q 1 :=
    actualNativeTestConnectingClass31
      (literalStandardTestOfClosed21 (algebraMap k (P k I)) a)
      (literalStandardTestOfClosed_represents21 (algebraMap k (P k I)) a)
  let pZ : Z.M →ₗ[R] S.M :=
    s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 (algebraMap k (P k I)) a)
  let qW : Submodule R (W.val.M →ₗ[R] S.M) := nulls R W.val.M S.M
  let n₀ : StableHom R W.val.M Z.M := (nulls R W.val.M Z.M).mkQ n
  have hz : literalCokerStableHOneEquiv31 s aAff C Q δ = (nulls R Z.M S.M).mkQ pZ :=
    literalStandardClosedConnectingClass_stablePositive21 s aAff a
  change stableCompAfter31 n₀ (literalCokerStableHOneEquiv31 s aAff C Q δ) = qW.mkQ (β.comp bot.p)
  calc
    _ = stableCompAfter31 n₀ ((nulls R Z.M S.M).mkQ pZ) :=
      congrArg (fun f : StableHom R Z.M S.M => stableCompAfter31 n₀ f) hz
    _ = qW.mkQ (pZ.comp n) := stableCompAfter_mkQ31 n pZ
    _ = _ := congrArg qW.mkQ hn

#print axioms literalFixedSuppliedStableHOneEquiv21
#print axioms literalFixedSuppliedStableHOne_connectingRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
