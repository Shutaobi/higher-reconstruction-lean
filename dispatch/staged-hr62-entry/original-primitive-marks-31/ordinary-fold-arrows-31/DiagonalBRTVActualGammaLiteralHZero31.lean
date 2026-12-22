import HigherReconstruction.DiagonalBRTVCommonGammaStableFactor31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31

/-! The actual Γ map on literal cokernel arrows descends to literal H⁰.
The stable relation is the checked relation on the same arrows and
finite projective R-modules, not a new hypothesis about Γ. -/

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

def actualGammaLiteralClosed31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    𝒢.obj (C₀ Q) ⟶ 𝒢.obj (C₀ T) :=
  𝒢.map (X:=C₀ Q) (Y:=C₀ T) (s.onLiteralClosedCoker31 x)

theorem actualGammaLiteralClosed_congr31 {Q T : Z2.Label F} (x y : (ℒ).ZMap Q T 0)
    (h : Table.degreeZero x = Table.degreeZero y) :
    D.actualGammaLiteralClosed31 x = D.actualGammaLiteralClosed31 y := by
  let a := BRTV.Source.regular_fibre (E.split m) (E.split_nz m)
  obtain ⟨M₀,hP,u,v,he⟩ := (s.originalLiteralStableCoker_class_iff31 x y a.nonzerodivisor).mp h
  letI : Module.Projective R M₀.M := hP
  exact (D.actualGammaProjection_projectiveStable_eq31
    (X:=C₀ Q) (Y:=C₀ T) (P:=⟨M₀⟩)
    (s.onLiteralClosedCoker31 x) (s.onLiteralClosedCoker31 y) u v he).1

def actualGammaLiteralHZeroMap31 {Q T : Z2.Label F} (x : (ℒ).Hom Q T 0) :
    𝒢.obj (C₀ Q) ⟶ 𝒢.obj (C₀ T) :=
  D.actualGammaLiteralClosed31 (pick ((ℒ).hom Q T) 0 x)

theorem actualGammaLiteralHZeroMap_cls31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    D.actualGammaLiteralHZeroMap31 (Table.degreeZero x) = D.actualGammaLiteralClosed31 x :=
  D.actualGammaLiteralClosed_congr31 _ _ (cls_pick _)

#print axioms actualGammaLiteralClosed31
#print axioms actualGammaLiteralClosed_congr31
#print axioms actualGammaLiteralHZeroMap_cls31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
