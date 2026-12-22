import HigherReconstruction.D5GeoBox

/-!
# Actual finiteness over the formal parameter disk

The unreduced relative and absolute Jacobian schemes are finite over O.
Their special fibres are finite-dimensional over K and supported at the
origin. This avoids invoking a separate properness theorem for this step.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Section
open Singular V
open MvPowerSeries (X C coeff constantCoeff HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

variable (c : K) (I : Ideal (S K))

def toQuot : O K →+* (S K ⧸ I) := (Ideal.Quotient.mk I).comp axis.toRingHom

omit [CharZero K] in
theorem toQuot_X : toQuot I PowerSeries.X = Ideal.Quotient.mk I 𝕋 :=
  congrArg (Ideal.Quotient.mk I) axis_X

theorem nilpotent (hI : relative c ≤ I)
    {f : S K} (hf : singSection c f = 0) :
    IsNilpotent (Ideal.Quotient.mk I f) := by
  obtain ⟨n,h⟩ := (Ideal.radical_mono hI) (ker_le_radical c (show f ∈
    RingHom.ker (singSection c) from hf))
  exact ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem];exact h⟩

theorem finite_base (hI : relative c ≤ I)
    (B : Type*) [CommRing B] [Algebra B (S K ⧸ I)]
    (hB : ∀ a, ∃ r : B, toQuot I a = algebraMap B _ r) : Module.Finite B (S K ⧸ I) := by
  refine Box.finite _ _ _ B ?_
    (nilpotent c I hI (section_x_zero c)) (nilpotent c I hI (section_y c))
    (nilpotent c I hI (section_z c))
  intro q
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨l,m,n,e⟩ := section_division c f
  obtain ⟨r,hr⟩ := hB (singSection c f)
  refine ⟨r,Ideal.Quotient.mk I l,Ideal.Quotient.mk I m,Ideal.Quotient.mk I n,?_⟩
  rw [← hr]
  conv_lhs => rw [e]
  rw [map_add,map_add,map_add,map_mul,map_mul,map_mul]
  rfl

theorem finite_over_axis (hI : relative c ≤ I) : (toQuot I).Finite := by
  letI := (toQuot I).toAlgebra
  exact finite_base c I hI (O K) (fun a => ⟨a,rfl⟩)

theorem finite_over_point (hI : relative c ≤ I) (ht : 𝕋 ∈ I) :
    Module.Finite K (S K ⧸ I) := by
  apply finite_base c I hI K
  intro a
  let r := PowerSeries.constantCoeff a
  have hz : (PowerSeries.X : O K) ∣ a - PowerSeries.C r :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub,PowerSeries.constantCoeff_C,sub_self])
  obtain ⟨s,hs⟩ := hz
  refine ⟨r,?_⟩
  have h : toQuot I (PowerSeries.C r) = algebraMap K _ r := by
    change Ideal.Quotient.mk I (axis (PowerSeries.C r)) = _
    rw [axis_C]
    rfl
  rw [← h,← sub_eq_zero,← map_sub,hs,map_mul,toQuot_X,Ideal.Quotient.eq_zero_iff_mem.mpr ht,
    zero_mul]

def fibre (I : Ideal (S K)) := I ⊔ Ideal.span {𝕋}

theorem finite_relative : (toQuot (relative c)).Finite := finite_over_axis c _ le_rfl

theorem finite_absolute : (toQuot (absolute c)).Finite := finite_over_axis c _ le_sup_left

theorem finite_fibre (hI : relative c ≤ I) : Module.Finite K (S K ⧸ fibre I) :=
  finite_over_point c _ (hI.trans le_sup_left)
    ((show Ideal.span ({𝕋} : Set (S K)) ≤ fibre I from le_sup_right) (Ideal.subset_span (by simp)))

def origin (K : Type*) [Field K] : Ideal (S K) := RingHom.ker constantCoeff

omit [CharZero K] in
theorem sectionConstant (f : S K) :
    PowerSeries.constantCoeff (singSection c f) = constantCoeff f := by
  obtain ⟨l,m,n,e⟩ := section_division c f
  conv_rhs => rw [e]
  simp [axis_const,relY,relZ,b1,b3,b4,b5,rootCore]

omit [CharZero K] in
theorem origin_eq : origin K = RingHom.ker (singSection c) ⊔ Ideal.span {𝕋} := by
  apply le_antisymm
  · intro f h
    have hh : PowerSeries.constantCoeff (singSection c f) = 0 := by
      rw [sectionConstant]
      exact h
    obtain ⟨g,hg⟩ := PowerSeries.X_dvd_iff.mpr hh
    have h₁ : f - 𝕋 * axis g ∈ RingHom.ker (singSection c) := by
      rw [RingHom.mem_ker,map_sub,map_mul,singSection_X,on_axis,hg]
      exact sub_self _
    have h₂ : 𝕋 * axis g ∈ Ideal.span ({𝕋} : Set (S K)) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    exact (Submodule.mem_sup.mpr ⟨_,h₁,_,h₂,sub_add_cancel _ _⟩)
  · apply sup_le
    · intro f h
      change constantCoeff f = 0
      rw [← sectionConstant c,RingHom.mem_ker.mp h,map_zero]
    · rw [Ideal.span_le]
      rintro f hf
      rw [Set.mem_singleton_iff] at hf
      exact hf.symm ▸ MvPowerSeries.constantCoeff_X t

theorem origin_support (hI : relative c ≤ I) (h : I ≤ absolute c) :
    (fibre I).radical = origin K := by
  apply le_antisymm
  · apply (RingHom.ker_isPrime constantCoeff).radical_le_iff.mpr
    rw [origin_eq c,fibre]
    exact sup_le_sup_right (h.trans (absolute_le c)) _
  · rw [origin_eq c]
    apply sup_le
    · exact (ker_le_radical c).trans (Ideal.radical_mono (hI.trans le_sup_left))
    · exact le_sup_right.trans Ideal.le_radical

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
