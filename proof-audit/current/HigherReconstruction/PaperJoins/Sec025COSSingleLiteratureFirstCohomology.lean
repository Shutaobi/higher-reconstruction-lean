import HigherReconstruction.PaperJoins.Sec025COSFirstCohomologyIsoOriginalUnitData
import HigherReconstruction.PaperJoins.Sec025COSOrdinaryMuActualObjectDegreeChains

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched DiagonalClasses
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A} {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- F₁ is the fixed cycle-valued restriction of the given external functor's
unary part, not an alternate quasi-isomorphism. No bijectivity is assumed.
A degree n homogeneous label in this source has bar degree n-1. -/
theorem originalCOS_unary_class_eq_of_true_basis21
    (D : Grid C objects) (W : Objectwise H g u m)
    (rho : PhysicalPositiveRho21 k H D.inc) (gr : actualCOSPhysicalDegreeZero21 D g rho)
    (chain : ∀ i j, (rho i j).comp (actualPositiveSignedBar21 H g m i j) =
      (actualPositiveSignedBar21 D.inc D.g D.raw i j).comp (rho i j))
    (coal : ∀ i j, (actualCOSColoredCoproduct21 k D.inc i j).comp (rho i j) =
      (actualCOSColoredCutMap21 H D.inc rho i j).comp (actualCOSColoredCoproduct21 k H i j))
    (i j : O) (n : ℤ)
    (F₁ : (zeroCode k (labels H g i j)).X n →ₗ[k] cycles (C.dg.hom (objects j) (objects i)) n)
    (matched : ∀ a : PhysicalSourceSlot21 H g i j n,
      let v := (originalCOSHomCoordinates21 k H g i j n).symm (Finsupp.single a (1:k))
      cls (C.dg.hom (objects j) (objects i)) n
        (originalCOS_physicalUnaryCycles21 D W rho gr chain coal i j n v) =
      cls (C.dg.hom (objects j) (objects i)) n (F₁ v)) :
    (cls (C.dg.hom (objects j) (objects i)) n).comp
      (originalCOS_physicalUnaryCycles21 D W rho gr chain coal i j n) =
    (cls (C.dg.hom (objects j) (objects i)) n).comp F₁ := by
  classical
  let e := originalCOSHomCoordinates21 k H g i j n
  let q := cls (C.dg.hom (objects j) (objects i)) n
  let L := q.comp (originalCOS_physicalUnaryCycles21 D W rho gr chain coal i j n)
  let R := q.comp F₁
  change L = R
  have h : L.comp e.symm.toLinearMap = R.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have one : L (e.symm (Finsupp.single a (1:k))) = R (e.symm (Finsupp.single a (1:k))) := matched a
    have hc : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
    rw [hc]
    simpa only [LinearMap.comp_apply, map_smul] using congrArg (fun y => c • y) one
  apply LinearMap.ext
  intro x
  calc
    L x = L (e.symm (e x)) := (congrArg L (e.symm_apply_apply x)).symm
    _ = R (e.symm (e x)) := DFunLike.congr_fun h (e x)
    _ = R x := congrArg R (e.symm_apply_apply x)

#print axioms originalCOS_unary_class_eq_of_true_basis21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
