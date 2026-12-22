import HigherReconstruction.GXGeometric

/-!
# The maximal augmentation ideal determined by the abstract algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

theorem free_unit [Fintype J] {x : Free k J} (hx : augFree k J x ≠ 0) : IsUnit x := by
  let a := augFree k J x
  let y := algebraMap k (Free k J) a⁻¹ * x
  have hy : augFree k J y = 1 := by
    unfold y
    rw [map_mul,AlgHom.commutes]
    exact inv_mul_cancel₀ hx
  have hz : Van 1 (1-y) := Van.one.mpr (by rw [map_sub,map_one,hy,sub_self])
  have hu := geo_unit hz
  rw [sub_sub_cancel] at hu
  have hc := ((isUnit_iff_ne_zero.mpr hx).map (algebraMap k (Free k J))).mul hu
  change IsUnit (algebraMap k (Free k J) a * (algebraMap k (Free k J) a⁻¹ * x)) at hc
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ (show a ≠ 0 from hx),map_one,one_mul] at hc
  exact hc

def πFree (W : Series k J) : Free k J →ₐ[k] JacRing W := (relations_two W).projection

theorem πFree_surjective (W : Series k J) : Function.Surjective (πFree W) :=
  (relations W).mkQ_surjective

variable {W : Series k J} (h : Normal (bouquet J) W)

theorem aug_πFree (x : Free k J) : aug h (πFree W x) = augFree k J x := rfl

include h in
theorem nontrivialJac : Nontrivial (JacRing W) := by
  refine ⟨0,1,fun he => (zero_ne_one : (0:k) ≠ 1) ?_⟩
  exact (map_zero (aug h)).symm.trans ((congrArg (aug h) he).trans (map_one (aug h)))

theorem jac_unit [Fintype J] (x : JacRing W) : IsUnit x ↔ aug h x ≠ 0 := by
  constructor
  · intro hx
    exact (hx.map (aug h)).ne_zero
  · obtain ⟨x,rfl⟩ := πFree_surjective W x
    intro hx
    rw [aug_πFree] at hx
    exact (free_unit hx).map (πFree W)

include h in
theorem jac_local [Fintype J] : IsLocalRing (JacRing W) := by
  letI := nontrivialJac h
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b he
  rw [jac_unit h,jac_unit h]
  by_cases ha : aug h a = 0
  · right
    have ht := congrArg (aug h) he
    rw [map_add,map_one,ha,zero_add] at ht
    exact ne_of_eq_of_ne ht one_ne_zero
  · exact Or.inl ha

/-- Algebra maps to the ground field cannot choose a different origin. -/
theorem aug_unique [Fintype J] (χ : JacRing W →ₐ[k] k) (x : JacRing W) :
    χ x = aug h x := by
  have hn : ¬ IsUnit (x - algebraMap k (JacRing W) (χ x)) := by
    intro hu
    have hv := hu.map χ
    rw [map_sub,AlgHom.commutes,show algebraMap k k (χ x) = χ x from rfl,sub_self] at hv
    exact not_isUnit_zero hv
  rw [jac_unit h,not_not,map_sub,AlgHom.commutes,show algebraMap k k (χ x) = χ x from rfl] at hn
  exact (sub_eq_zero.mp hn).symm

theorem preserve_aug [Fintype J] {K : Type u} {U : Series k K}
    (g : Normal (bouquet K) U) (φ : JacRing W →ₐ[k] JacRing U) (x : JacRing W) :
    aug g (φ x) = aug h x := aug_unique h ((aug g).comp φ) x

#print axioms jac_local
#print axioms preserve_aug
end HigherReconstruction.PCDual.GZ.Jacobi
