import HigherReconstruction.DiagonalBRTVLiteralStableHeadCanonicalQPerfDiagram21

/-! Compare the literal Z of the original closed a with the exact given W
over their common Cone(g), and compare their actual suspension quotients
over A[1]. Here d is the same chosen stable-head factor. The resulting
qPerf comparison preserves the two original marks. It is not an
identification with arbitrary chosen stable representatives or Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
open CategoryTheory BoundedCoh SYStalk.StalkBounded
universe v w

private theorem literalCommonQPerfConeSquares21
    {D : Type v} [Category.{w} D] {B C Z W S S' A : D}
    (i : B ⟶ C) (iz : B ⟶ Z) (iw : B ⟶ W) (pz : Z ⟶ S) (pw : W ⟶ S') (j : C ⟶ A)
    (eZ : C ≅ Z) (eW : C ≅ W) (sZ : S ≅ A) (sW : S' ≅ A)
    (hlZ : i ≫ eZ.hom = iz) (hlW : i ≫ eW.hom = iw)
    (hrZ : eZ.hom ≫ pz ≫ sZ.hom = j) (hrW : eW.hom ≫ pw ≫ sW.hom = j) :
    iz ≫ (eZ.symm ≪≫ eW).hom = iw ∧
      (eZ.symm ≪≫ eW).hom ≫ pw = pz ≫ (sZ ≪≫ sW.symm).hom := by
  constructor
  · change iz ≫ (eZ.inv ≫ eW.hom) = iw
    calc
      _ = (i ≫ eZ.hom) ≫ (eZ.inv ≫ eW.hom) :=
        congrArg (fun f : B ⟶ Z => f ≫ (eZ.inv ≫ eW.hom)) hlZ.symm
      _ = i ≫ (eZ.hom ≫ eZ.inv) ≫ eW.hom := by simp only [Category.assoc]
      _ = _ := by rw [eZ.hom_inv_id, Category.id_comp, hlW]
  · have h : eW.hom ≫ pw ≫ sW.hom = eZ.hom ≫ pz ≫ sZ.hom := hrW.trans hrZ.symm
    have h' : eW.hom ≫ pw = (eZ.hom ≫ pz ≫ sZ.hom) ≫ sW.inv := by
      calc
        _ = eW.hom ≫ pw ≫ (sW.hom ≫ sW.inv) := by rw [sW.hom_inv_id, Category.comp_id]
        _ = (eW.hom ≫ pw ≫ sW.hom) ≫ sW.inv := by simp only [Category.assoc]
        _ = _ := congrArg (fun f : C ⟶ A => f ≫ sW.inv) h
    change (eZ.inv ≫ eW.hom) ≫ pw = pz ≫ (sZ.hom ≫ sW.inv)
    calc
      _ = eZ.inv ≫ (eW.hom ≫ pw) := Category.assoc _ _ _
      _ = eZ.inv ≫ ((eZ.hom ≫ pz ≫ sZ.hom) ≫ sW.inv) :=
        congrArg (fun f : C ⟶ S' => eZ.inv ≫ f) h'
      _ = (eZ.inv ≫ eZ.hom) ≫ pz ≫ (sZ.hom ≫ sW.inv) := by simp only [Category.assoc]
      _ = _ := by rw [eZ.inv_hom_id, Category.id_comp]

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStableHeadQPerfTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStableHeadQPerfTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

def literalSameStableHeadFixedQPerfComparison21 [Module.Projective R J'.M]
    (a : (ℒ).ZMap Q T 0) (aAff : Affine F)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :
    let L := qAc R ⋙ qPerf31 R
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let S₀ := s.entryCok (Factor.literalSuspendFactor31 Q.down)
    let botZ := literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor
    let iZ : object (s.entryCok T.down) ⟶ object Z :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=Z) botZ.i
    let iW : object (s.entryCok T.down) ⟶ object W :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i
    let pZ : object Z ⟶ object S₀ := SYStalk.StalkComplex.morphism (M:=Z) (N:=S₀) botZ.p
    let pW : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p;
    {e : (L.obj (object Z) ≅ L.obj (object W)) × (L.obj (object S₀) ≅ L.obj (object S')) //
      (L.map iZ ≫ e.1.hom = L.map iW) ∧
      (e.1.hom ≫ L.map pW = L.map pZ ≫ e.2.hom)} := by
  intro L Z S₀ botZ iZ iW pZ pW
  let z := literalStableHeadCanonicalQPerfDiagram21 s a aAff g d hd
  let w := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
  refine ⟨⟨z.1.1.symm ≪≫ w.1.1, z.1.2 ≪≫ w.1.2.symm⟩, ?_⟩
  exact literalCommonQPerfConeSquares21 _ (L.map iZ) (L.map iW)
    (L.map pZ) (L.map pW) _ z.1.1 w.1.1 z.1.2 w.1.2
      z.2.1 w.2.1 z.2.2 w.2.2

#print axioms literalSameStableHeadFixedQPerfComparison21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
