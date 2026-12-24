import D5ActualCentralMcKayD5OriginalUpperRead
import Mathlib.Tactic.NormNum

/-! The literal original Du Val surface origin, pulled to its named formal
binary cover. The *kernel of its actual residue homomorphism* has 24th
power zero. This supplies upperNil without a representation-theoretic
assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

private theorem originalTwoAxisUpperAugmentation81 {K : Type u} [Field K] (f : MvPowerSeries Bool K)
    (h : MvPowerSeries.constantCoeff f = 0) :
    f ∈ axisOriginIdeal (X false) (X true) := by
  classical
  let f₁ : MvPowerSeries Bool K := fun n => if n false=0 then 0 else MvPowerSeries.coeff n f
  have a : (X false : MvPowerSeries Bool K) ∣ f₁ := by
    apply MvPowerSeries.X_dvd_iff.mpr
    intro m hm
    change (if m false=0 then 0 else MvPowerSeries.coeff m f) = 0
    simp [hm]
  have b : (X true : MvPowerSeries Bool K) ∣ f - f₁ := by
    apply MvPowerSeries.X_dvd_iff.mpr
    intro m hm
    rw [map_sub]
    change MvPowerSeries.coeff m f - (if m false=0 then 0 else MvPowerSeries.coeff m f) = 0
    by_cases z : m false=0
    · have m0 : m = 0 := by ext j; cases j <;> assumption
      rw [if_pos z, sub_zero, m0]
      exact h
    · simp [z]
  have a₁ : f₁ ∈ (Ideal.span {X false} : Ideal (MvPowerSeries Bool K)) :=
    Ideal.mem_span_singleton.mpr a
  have b₁ : f-f₁ ∈ (Ideal.span {X true} : Ideal (MvPowerSeries Bool K)) :=
    Ideal.mem_span_singleton.mpr b
  have la : (Ideal.span {X false} : Ideal (MvPowerSeries Bool K)) ≤
      axisOriginIdeal (X false) (X true) := le_sup_left
  have lb : (Ideal.span {X true} : Ideal (MvPowerSeries Bool K)) ≤
      axisOriginIdeal (X false) (X true) := le_sup_right
  have mem := (axisOriginIdeal (X false) (X true)).add_mem (la a₁) (lb b₁)
  have eqn : f₁ + (f-f₁) = f := by abel
  simpa only [eqn] using mem

variable (K : Type u) [Field K] [CharZero K] (i : K) (hi : i^2 = -1)

def originalDuValThreeCoordinatePoint81 : Ideal (OriginalD5DuValRing K) :=
  Ideal.span (Set.range fun j : HigherReconstruction.D5Contact.Formal.Geometry.Chart.Axis =>
    Ideal.Quotient.mk _ (X j : HigherReconstruction.D5Contact.Formal.Geometry.Chart.Ring3 K))

def originalBinaryFibreScalarIdeal81 : Ideal (D5McKayUpperRing K) :=
  (originalDuValThreeCoordinatePoint81 K).map (originalD5DuValMcKayRead K i hi)

abbrev OriginalBinaryFibreScalars81 := D5McKayUpperRing K ⧸ originalBinaryFibreScalarIdeal81 K i hi

private theorem originalBinaryFibreOverUpperConstant81 :
    originalBinaryFibreScalarIdeal81 K i hi ≤ RingHom.ker MvPowerSeries.constantCoeff := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change MvPowerSeries.constantCoeff (originalD5DuValMcKayRead K i hi (Ideal.Quotient.mk _ (X j))) = 0
  rw [originalD5DuValMcKayRead_X]
  cases j <;> simp [originalD5McKayUpperVar, invariantX, invariantY, invariantZ]

def originalBinaryFibreAugment81 : OriginalBinaryFibreScalars81 K i hi →ₐ[K] K where
  toRingHom := Ideal.Quotient.lift _ MvPowerSeries.constantCoeff
    (fun _ h => originalBinaryFibreOverUpperConstant81 K i hi h)
  commutes' := by
    intro b
    change MvPowerSeries.constantCoeff (C b : MvPowerSeries Bool K) = b
    simp

private theorem originalAxisNilFromPurePowers81 {B : Type u} [CommRing B] (a b : B)
    (aa : a^12=0) (bb : b^12=0) : (axisOriginIdeal a b)^24 = ⊥ := by
  let I : Ideal B := Ideal.span {a}
  let J : Ideal B := Ideal.span {b}
  have hI : I^12 = ⊥ := by
    change (Ideal.span {a})^12 = (⊥ : Ideal B)
    rw [Ideal.span_singleton_pow, aa]; simp
  have hJ : J^12 = ⊥ := by
    change (Ideal.span {b})^12 = (⊥ : Ideal B)
    rw [Ideal.span_singleton_pow, bb]; simp
  apply le_antisymm _ bot_le
  change (I⊔J)^(12+12) ≤ ⊥
  have hv : (I⊔J)^(12+12) ≤ I^12 ⊔ J^12 := Ideal.sup_pow_add_le_pow_sup_pow
  simpa only [hI,hJ,sup_idem] using hv

theorem originalBinaryClosedAugmentationNilpotent24AtActualDuVal81 :
    (RingHom.ker (originalBinaryFibreAugment81 K i hi).toRingHom)^24 = ⊥ := by
  let B := OriginalBinaryFibreScalars81 K i hi
  let π := Ideal.Quotient.mk (originalBinaryFibreScalarIdeal81 K i hi)
  let q := originalBinaryFibreAugment81 K i hi
  let a : B := π (X false)
  let b : B := π (X true)
  have col (j : HigherReconstruction.D5Contact.Formal.Geometry.Chart.Axis) :
      π (originalD5McKayUpperVar K i j) = 0 := by
    rw [← originalD5DuValMcKayRead_X K i hi j]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j,rfl⟩)
  let ρ : K →+* B := π.comp C
  have hh : 2 * ρ (1/2) = 1 := by
    have h := congrArg ρ (show (2:K)*(1/2)=1 by norm_num)
    simpa only [map_mul,map_ofNat,map_one] using h
  have hj : (ρ i)^2 = -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg ρ hi
  have hy : invariantY a b (ρ i) (ρ (1/2)) ∈ (⊥ : Ideal B) := by
    change invariantY a b (ρ i) (ρ (1/2)) = 0
    simpa only [a,b,ρ,RingHom.comp_apply,originalD5McKayUpperVar,invariantY,
      map_mul,map_add,map_pow] using col .z
  have hz : invariantZ a b ∈ (⊥ : Ideal B) := by
    change invariantZ a b = 0
    simpa only [a,b,originalD5McKayUpperVar,invariantZ,map_pow,map_mul] using col .u
  obtain ⟨aa,bb⟩ := invariantOrigin_axes_pow_mem a b (ρ i) (ρ (1/2)) hj hh ⊥ hy hz
  have nil := originalAxisNilFromPurePowers81 a b aa bb
  have ker_le : RingHom.ker q.toRingHom ≤ axisOriginIdeal a b := by
    intro z h
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    change MvPowerSeries.constantCoeff y=0 at h
    have hmem := Ideal.mem_map_of_mem π (originalTwoAxisUpperAugmentation81 y h)
    simpa only [axisOriginIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton] using hmem
  apply le_antisymm _ bot_le
  exact (Ideal.pow_right_mono ker_le 24).trans nil.le

#print axioms originalBinaryClosedAugmentationNilpotent24AtActualDuVal81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
