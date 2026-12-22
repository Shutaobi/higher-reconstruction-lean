import HigherReconstruction.DiagonalBRTVActualGammaLiteralHZero31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31

/-! The literal matrix H⁰ category maps to the actual Γ projection
on cokernels. This ordinary functor and the existing S cokernel functor
have the correct objectwise matches; naturality is not automatic. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open Periodic
open DiagonalClasses (cls exacts pick cls_pick)
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "F" => (E.split m).normalized.potential
local notation "s" => BRTV.Source.presentation (E.split m) (E.chart m)
local notation "ℒ" => (ordinary F).model.dg
local notation "𝒢" => D.comparison.originalGammaInSing31 D.free.image
local notation "C₀" => (fun Q : Z2.Label F => (⟨s.entryCok Q.down⟩ : OriginalCohCat31 R))

theorem actualGammaLiteralHZeroMap_one31 (Q : Z2.Label F) :
    D.actualGammaLiteralHZeroMap31 ((ℒ).ident Q) =
      (𝟙 (𝒢.obj (C₀ Q)) : 𝒢.obj (C₀ Q) ⟶ 𝒢.obj (C₀ Q)) := by
  change D.actualGammaLiteralHZeroMap31
    (Table.degreeZero (Z2.literalClosedOne31 (algebraMap k (P k I)) Q)) = _
  rw [D.actualGammaLiteralHZeroMap_cls31]
  change 𝒢.map (X:=C₀ Q) (Y:=C₀ Q)
    (s.onLiteralClosedCoker31 (Z2.literalClosedOne31 (algebraMap k (P k I)) Q)) = _
  rw [s.onLiteralClosedCoker_one31]
  exact 𝒢.map_id (C₀ Q)

theorem actualGammaLiteralHZeroMap_comp31 {Q T W : Z2.Label F}
    (x : (ℒ).Hom Q T 0) (y : (ℒ).Hom T W 0) :
    D.actualGammaLiteralHZeroMap31 ((ℒ).comp (zero_add (0:ℤ)) y x) =
      D.actualGammaLiteralHZeroMap31 x ≫ D.actualGammaLiteralHZeroMap31 y := by
  obtain ⟨f,rfl⟩ := (exacts ((ℒ).hom T W) 0).mkQ_surjective y
  obtain ⟨g,rfl⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective x
  rw [(ℒ).comp_cls (zero_add (0:ℤ)) f g]
  rw [D.actualGammaLiteralHZeroMap_cls31,D.actualGammaLiteralHZeroMap_cls31,
    D.actualGammaLiteralHZeroMap_cls31]
  have h := s.onLiteralClosedCoker_comp31 (Q:=Q) (T:=T) (W:=W) f g
  exact (congrArg (fun z : (C₀ Q) ⟶ (C₀ W) => 𝒢.map z) h).trans
    (𝒢.map_comp (X:=C₀ Q) (Y:=C₀ T) (Z:=C₀ W)
      (s.onLiteralClosedCoker31 g) (s.onLiteralClosedCoker31 f))

def actualGammaLiteralHZeroFunctor31 :
    Table.OriginalHZeroObj31 (ℒ) ⥤ Table.OriginalHZeroObj31 D.comparison.singular.model.dg where
  obj Q := 𝒢.obj (C₀ Q.val)
  map {Q T} f := D.actualGammaLiteralHZeroMap31 (Q:=Q.val) (T:=T.val) f
  map_id Q := D.actualGammaLiteralHZeroMap_one31 Q.val
  map_comp {Q T W} f g := D.actualGammaLiteralHZeroMap_comp31 (Q:=Q.val) (T:=T.val) (W:=W.val) f g

#print axioms actualGammaLiteralHZeroMap_one31
#print axioms actualGammaLiteralHZeroMap_comp31
#print axioms actualGammaLiteralHZeroFunctor31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
