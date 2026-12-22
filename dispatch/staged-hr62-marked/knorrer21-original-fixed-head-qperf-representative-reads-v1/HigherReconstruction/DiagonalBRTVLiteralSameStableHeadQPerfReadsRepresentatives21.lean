import HigherReconstruction.DiagonalBRTVLiteralSameStableHeadFixedQPerfComparison21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfThirdNaturality21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingNaturality21

/-! The actual bivariant comparison reads the preselected ordinary arrows
m and alpha from the same stable-head triangle normalization. The
pointwise hypotheses are exactly the forward reads of the 8304 witness.
The auxiliary Z leg is bent by +i*d; neither W nor its top row changes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStableHeadRepresentativeTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStableHeadRepresentativeTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

theorem literalSameStableHeadFixedQPerf_readsRepresentatives21 [Module.Projective R J'.M]
    (a : (ℒ).ZMap Q T 0) (aAff : Affine F)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down))
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (hu₀ : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z)) :
    let L := qAc R ⋙ qPerf31 R
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let S₀ := s.entryCok (Factor.literalSuspendFactor31 Q.down)
    let e := literalSameStableHeadFixedQPerfComparison21 s J' W S' top bot g b' hl hr a aAff d hd;
    (e.1.1.hom = L.map
      (show object Z ⟶ object W from SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m)) ∧
    (e.1.2.hom = L.map
      (show object S₀ ⟶ object S' from SYStalk.StalkComplex.morphism (M:=S₀) (N:=S') α)) := by
  intro L Z S₀ e
  let J := s.literalShiftFreeCoh31 Q.down
  let A := s.entryCok Q.down
  let X : BoundedCoh R := nativeShift31 (object A) 1
  let topZ : Slice R A.M J.M S₀.M := literalSignedShiftSlice21 s Q aAff
  let B := s.entryCok T.down
  let botZ : Slice R B.M Z.M S₀.M := literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor
  let b : J.M →ₗ[R] Z.M := literalStableHeadCanonicalFreeLeg21 s a d
  have hz := literalStableHeadCanonicalAdjustedRows21 s a aAff.nonzerodivisor g d hd
  have hmiZ (y : B.M) : m (botZ.i y) = bot.i y := hmi y
  have hmbZ (z : J.M) : m (b z) = b' (u₀ z) := by
    change m (literalStandardClosedCokerBottomR21 s a z + botZ.i (d z)) = _
    calc
      _ = m (literalStandardClosedCokerBottomR21 s a z) + m (botZ.i (d z)) := map_add m _ _
      _ = (b' (u₀ z) - bot.i (d z)) + bot.i (d z) :=
        congrArg₂ (fun x y : W.M => x+y) (hmb z) (hmiZ (d z))
      _ = _ := sub_add_cancel _ _
  letI : Module.Projective R J.M := literalShiftFreeCoh_projective21 s Q.down
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=B) g
  let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
  let a₀ : object S₀ ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S₀) (N:=S') α
  let rZ : L.obj C ≅ L.obj (object Z) :=
    (literalFixedStableRowsQPerfThirdIso21 s J Z S₀ topZ botZ g b hz.1 hz.2).1
  let rW : L.obj C ≅ L.obj (object W) :=
    (literalFixedStableRowsQPerfThirdIso21 s J' W S' top bot g b' hl hr).1
  have hmr : rZ.hom ≫ L.map μ = rW.hom :=
    literalFixedStableRows_qPerfThird_natural21 s J J' Z W S₀ S' topZ top botZ bot g b b'
      hz.1 hz.2 hl hr u₀ hu₀ m hmiZ hmbZ
  let δ := (literalFixedStableRowsTopConnectingQAc21 s J S₀ topZ).1
  let δ' := (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1
  let ν : X ⟶ X := (literalStalkShiftOneNegIso21 A).hom
  let sZ : L.obj (object S₀) ≅ L.obj X := literalFixedStableRowsPositiveSuspensionIso21 s J S₀ topZ
  let sW : L.obj (object S') ≅ L.obj X := literalFixedStableRowsPositiveSuspensionIso21 s J' S' top
  have ha : (qAc R).map a₀ ≫ δ' = δ :=
    literalFixedStableRowsTopConnecting_naturalQAc21 s J J' S₀ S' topZ top u₀ hu₀ α hα
  have ha₁ : L.map a₀ ≫ (qPerf31 R).map δ' = (qPerf31 R).map δ := by
    calc
      _ = (qPerf31 R).map ((qAc R).map a₀ ≫ δ') :=
        (Functor.map_comp (qPerf31 R) ((qAc R).map a₀) δ').symm
      _ = _ := congrArg (fun f => (qPerf31 R).map f) ha
  have hs : L.map a₀ ≫ sW.hom = sZ.hom := by
    change L.map a₀ ≫ (qPerf31 R).map δ' ≫ L.map ν =
      (qPerf31 R).map δ ≫ L.map ν
    rw [← Category.assoc, ha₁]
  change (rZ.inv ≫ rW.hom = L.map μ) ∧ (sZ.hom ≫ sW.inv = L.map a₀)
  constructor
  · calc
      _ = rZ.inv ≫ (rZ.hom ≫ L.map μ) :=
        congrArg (fun f : L.obj C ⟶ L.obj (object W) => rZ.inv ≫ f) hmr.symm
      _ = (rZ.inv ≫ rZ.hom) ≫ L.map μ := (Category.assoc _ _ _).symm
      _ = _ := by rw [rZ.inv_hom_id, Category.id_comp]
  · calc
      _ = (L.map a₀ ≫ sW.hom) ≫ sW.inv :=
        congrArg (fun f : L.obj (object S₀) ⟶ L.obj X => f ≫ sW.inv) hs.symm
      _ = L.map a₀ ≫ sW.hom ≫ sW.inv := Category.assoc _ _ _
      _ = _ := by rw [sW.hom_inv_id, Category.comp_id]

#print axioms literalSameStableHeadFixedQPerf_readsRepresentatives21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
