import HigherReconstruction.DiagonalBRTVActualSelectedCommonInverseEta31
import HigherReconstruction.DiagonalBRTVSelectedOriginalCommonMatch31

/-!
The inverse square for the already induced eta reads as an exact
degree -1 boundary in the original marked S. The old S factor is
the chosen lift of the very same common inverse, not a new inverse
path; the Gamma and eta representatives are taken at the actual
original endpoint marks.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
open DiagonalClasses (cls cls_eq pick cls_pick)
open DiagonalEnriched (boundaries boundary_at)
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Common.add Common.mod Common.finite
private abbrev commonInverseBoundaryGamma31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev commonInverseBoundaryS31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
private abbrev commonInverseBoundaryTable31 (D : Common E M K m) :=
  D.comparison.singular.model.dg
local notation "𝒢" => commonInverseBoundaryGamma31 D
local notation "𝒬" => commonInverseBoundaryS31 D
local notation "T" => commonInverseBoundaryTable31 D
local notation "C₀" => actualSelectedAlphaCoker31 E m
local notation "N₀" => actualSelectedAlphaResidue31 R

def actualSelectedGammaInverseCycle31 : (T).ZMap ((𝒢).obj N₀).val ((𝒢).obj C₀).val 0 :=
  pick _ _ D.actualSelectedAlphaGammaIso31.inv

def actualSelectedOldCommonInverseCycle31 : (T).ZMap ((𝒬).obj N₀).val ((𝒬).obj C₀).val 0 :=
  (selectedOriginalCommonMatch31 (BRTV.Source.presentation (E.split m) (E.chart m))
    (E.split m).normalized.chart.h (E.split m).normalized.chart.hb
    D.comparison.singular D.marked.pv (parameters k I)
    ((E.split m).preserves_nonzero (E.split_nz m))).g

theorem actualSelectedOldCommonInverseCycle31_cls :
    Table.degreeZero D.actualSelectedOldCommonInverseCycle31 = D.actualSelectedCommonSIso31.inv :=
  originalCycleSection_cls31 D.comparison.singular _ _ D.actualSelectedCommonSIso31.inv

def actualSelectedInverseEtaDefect31 (eta : (𝒢).obj N₀ ≅ (𝒬).obj N₀) :
    ((T).hom ((𝒢).obj N₀).val ((𝒬).obj C₀).val).X 0 := by
  let H := (T).hom ((𝒢).obj N₀).val ((𝒬).obj C₀).val
  let l : (T).ZMap ((𝒢).obj N₀).val ((𝒬).obj C₀).val 0 :=
    (T).zcomp (zero_add (0:ℤ))
      (D.comparison.originalGammaEtaClosedRep31 D.free.image (D.actualSelectedAlphaSourceEta31 eta))
      D.actualSelectedGammaInverseCycle31
  let r : (T).ZMap ((𝒢).obj N₀).val ((𝒬).obj C₀).val 0 :=
    (T).zcomp (zero_add (0:ℤ)) D.actualSelectedOldCommonInverseCycle31
      (D.comparison.originalGammaEtaClosedRep31 D.free.image eta)
  exact @Sub.sub (H.X 0) _ l.val r.val

theorem actualSelectedCommonInverseEta_boundary31 (eta : (𝒢).obj N₀ ≅ (𝒬).obj N₀) :
    ∃ h : ((T).hom ((𝒢).obj N₀).val ((𝒬).obj C₀).val).X (-1),
      ((T).hom ((𝒢).obj N₀).val ((𝒬).obj C₀).val).d (-1) h =
        D.actualSelectedInverseEtaDefect31 eta := by
  let p := D.comparison.originalGammaEtaClosedRep31 D.free.image (D.actualSelectedAlphaSourceEta31 eta)
  let q := D.comparison.originalGammaEtaClosedRep31 D.free.image eta
  let u := D.actualSelectedGammaInverseCycle31
  let v := D.actualSelectedOldCommonInverseCycle31
  let l : (T).ZMap ((𝒢).obj N₀).val ((𝒬).obj C₀).val 0 := (T).zcomp (zero_add (0:ℤ)) p u
  let r : (T).ZMap ((𝒢).obj N₀).val ((𝒬).obj C₀).val 0 := (T).zcomp (zero_add (0:ℤ)) v q
  let H := (T).hom ((𝒢).obj N₀).val ((𝒬).obj C₀).val
  have hp : Table.degreeZero p = (D.actualSelectedAlphaSourceEta31 eta).hom :=
    D.comparison.originalGammaEtaClosedRep31_cls D.free.image (D.actualSelectedAlphaSourceEta31 eta)
  have hq : Table.degreeZero q = eta.hom :=
    D.comparison.originalGammaEtaClosedRep31_cls D.free.image eta
  have hu : Table.degreeZero u = D.actualSelectedAlphaGammaIso31.inv := cls_pick _
  have hv : Table.degreeZero v = D.actualSelectedCommonSIso31.inv :=
    D.actualSelectedOldCommonInverseCycle31_cls
  have hl : Table.degreeZero l =
      D.actualSelectedAlphaGammaIso31.inv ≫ (D.actualSelectedAlphaSourceEta31 eta).hom := by
    change Table.degreeZero l = (T).comp (zero_add (0:ℤ))
      (D.actualSelectedAlphaSourceEta31 eta).hom D.actualSelectedAlphaGammaIso31.inv
    rw [← hp,← hu]
    exact ((T).comp_cls (zero_add (0:ℤ)) p u).symm
  have hr : Table.degreeZero r = eta.hom ≫ D.actualSelectedCommonSIso31.inv := by
    change Table.degreeZero r =
      (T).comp (zero_add (0:ℤ)) D.actualSelectedCommonSIso31.inv eta.hom
    rw [← hq,← hv]
    exact ((T).comp_cls (zero_add (0:ℤ)) v q).symm
  have hEq := hl.trans ((D.actualSelectedAlphaEta_inverseSquare31 eta).trans hr.symm)
  let y : H.X ((-1:ℤ)+1) := @Sub.sub (H.X 0) _ l.val r.val
  have hy : y ∈ boundaries H ((-1:ℤ)+1) := by
    change (@Sub.sub (H.X 0) _ l.val r.val) ∈ boundaries H 0
    exact (cls_eq l r).mp hEq
  exact (boundary_at (D:=H) (n:=(-1:ℤ)) y).mp hy

#print axioms actualSelectedOldCommonInverseCycle31_cls
#print axioms actualSelectedCommonInverseEta_boundary31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
