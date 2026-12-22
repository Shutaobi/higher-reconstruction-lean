import HigherReconstruction.DiagonalBRTVPointAmbientKoszul31
import HigherReconstruction.DiagonalBRTVPointKoszulExact31
import HigherReconstruction.DiagonalExteriorPeak

/-! Recover a primitive in the exact exterior cardinality using the
projection on the same native exterior basis. The pure ambient
augmentation is read at the same vacuum coordinate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators
open DiagonalExterior DiagonalWeights ExteriorFiniteBasis KoszulExteriorCone
open DiagonalTower
universe u
variable (k I : Type u) [Field k] [Fintype I]

private def pointKoszulMask31 (n : ℤ) : (Leg I →₀ P k I) →ₗ[P k I] (Leg I →₀ P k I) where
  toFun x := x.filter (fun j => len I j+n=0)
  map_add' x y := by
    ext i
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split <;> simp
  map_smul' a x := by
    ext i
    simp only [Finsupp.filter_apply, Finsupp.smul_apply, RingHom.id_apply]
    split <;> simp

def pointKoszulProject31 (n : ℤ) : Module.End (P k I) (PointAmbientExterior31 k I) :=
  ((exteriorPiBasis (P k I) I).repr.symm.toLinearMap).comp
    ((pointKoszulMask31 k I n).comp ((exteriorPiBasis (P k I) I).repr.toLinearMap))

theorem pointKoszulProject31_coord (n : ℤ) (x : PointAmbientExterior31 k I) (i : Leg I) :
    (exteriorPiBasis (P k I) I).repr (pointKoszulProject31 k I n x) i =
      if len I i+n=0 then (exteriorPiBasis (P k I) I).repr x i else 0 := by
  change (exteriorPiBasis (P k I) I).repr
      ((exteriorPiBasis (P k I) I).repr.symm
        ((pointKoszulMask31 k I n) ((exteriorPiBasis (P k I) I).repr x))) i = _
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.filter_apply _ _ _

theorem pointKoszulProject31_mem (n : ℤ) (x : PointAmbientExterior31 k I) :
    pointKoszulProject31 k I n x ∈ pointKoszulSlab31 k I n := by
  intro i hi
  change (exteriorPiBasis (P k I) I).repr (pointKoszulProject31 k I n x) i = 0
  rw [pointKoszulProject31_coord, if_neg hi]

theorem pointKoszulProject31_fixed (n : ℤ) (x : PointAmbientExterior31 k I)
    (hx : x ∈ pointKoszulSlab31 k I n) : pointKoszulProject31 k I n x = x := by
  apply (exteriorPiBasis (P k I) I).repr.injective
  ext i
  rw [pointKoszulProject31_coord]
  by_cases hi : len I i+n=0
  · rw [if_pos hi]
  · rw [if_neg hi, hx i hi]

theorem pointKoszulProject31_killed (m n : ℤ) (x : PointAmbientExterior31 k I)
    (hx : x ∈ pointKoszulSlab31 k I m) (h : m ≠ n) : pointKoszulProject31 k I n x = 0 := by
  apply (exteriorPiBasis (P k I) I).repr.injective
  ext i
  rw [pointKoszulProject31_coord, map_zero, Finsupp.zero_apply]
  by_cases hi : len I i+n=0
  · rw [if_pos hi, hx i (by omega)]
  · rw [if_neg hi]

private theorem pointKoszulSlab31_basis (j : Leg I) :
    exteriorPiBasis (P k I) I j ∈ pointKoszulSlab31 k I (-len I j) := by
  classical
  intro i hi
  change (exteriorPiBasis (P k I) I).repr (exteriorPiBasis (P k I) I j) i = 0
  have hij : j ≠ i := by
    intro eq
    subst j
    exact hi (add_neg_cancel _)
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hij.symm]

theorem pointKoszulProject31_comm (n : ℤ) :
    (pointKoszulProject31 k I (n+1)).comp (pointAmbientContract31 k I) =
      (pointAmbientContract31 k I).comp (pointKoszulProject31 k I n) := by
  apply (exteriorPiBasis (P k I) I).ext
  intro j
  let e := exteriorPiBasis (P k I) I j
  change pointKoszulProject31 k I (n+1) (pointAmbientContract31 k I e) =
    pointAmbientContract31 k I (pointKoszulProject31 k I n e)
  have he : e ∈ pointKoszulSlab31 k I (-len I j) := pointKoszulSlab31_basis k I j
  have hc := pointKoszulSlab31_contract_mem k I (-len I j) e he
  by_cases h : -len I j = n
  · rw [h] at he hc
    rw [pointKoszulProject31_fixed k I (n+1) _ hc, pointKoszulProject31_fixed k I n e he]
  · rw [pointKoszulProject31_killed k I _ _ _ hc (by omega),
      pointKoszulProject31_killed k I _ _ e he h, map_zero]

theorem pointKoszulSlab31_aug_zero (n : ℤ) (hn : n ≠ 0) (x : pointKoszulSlab31 k I n) :
    aug x.val = 0 := by
  rw [← aug_coord]
  exact x.property (DiagonalExterior.vacuum (Fintype.card I)) (by
    change weight (Fintype.card I) (DiagonalExterior.vacuum (Fintype.card I)) + n ≠ 0
    rw [DiagonalExterior.vacuum_weight, zero_add]
    exact hn)

theorem pointAmbientKoszul31_exact_away_zero (n : ℤ) (hn : n+1 ≠ 0)
    (x : (pointAmbientKoszul31 k I).X (n+1)) (hx : (pointAmbientKoszul31 k I).d (n+1) x = 0) :
    ∃ y : (pointAmbientKoszul31 k I).X n, (pointAmbientKoszul31 k I).d n y = x := by
  classical
  change ∃ y : pointKoszulSlab31 k I n, pointKoszulSlab31_d k I n y = x
  have hcycle : pointAmbientContract31 k I x.val = 0 := congrArg Subtype.val hx
  have hau : aug x.val ∈ IsLocalRing.maximalIdeal (P k I) := by
    rw [pointKoszulSlab31_aug_zero k I (n+1) hn x]
    exact Submodule.zero_mem _
  obtain ⟨y,hy⟩ := (PointKoszulExact31.pointAmbientCoordinateExact31 (k:=k) (I:=I)).lift_cycle x.val hcycle hau
  refine ⟨⟨pointKoszulProject31 k I n y, pointKoszulProject31_mem k I n y⟩, Subtype.ext ?_⟩
  have h := LinearMap.congr_fun (pointKoszulProject31_comm k I n) y
  change pointKoszulProject31 k I (n+1) (pointAmbientContract31 k I y) =
    pointAmbientContract31 k I (pointKoszulProject31 k I n y) at h
  rw [hy, pointKoszulProject31_fixed k I (n+1) x.val x.property] at h
  exact h.symm

#print axioms pointKoszulProject31_coord
#print axioms pointKoszulProject31_mem
#print axioms pointKoszulProject31_fixed
#print axioms pointKoszulProject31_killed
#print axioms pointKoszulProject31_comm
#print axioms pointKoszulSlab31_aug_zero
#print axioms pointAmbientKoszul31_exact_away_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
