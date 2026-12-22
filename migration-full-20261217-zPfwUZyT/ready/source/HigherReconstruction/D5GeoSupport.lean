import HigherReconstruction.D5GeoJacobian
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reduced singular loci of the four-variable completed family

The relative and the absolute Jacobian quotients have the same
reduction, namely the true complete section K[[t]]. The comparison
is induced by evaluation, not an abstract identification of points.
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

variable (c : K)

def relative : Ideal (S K) :=
  Ideal.span {H_c c,deriv x (H_c c),deriv y (H_c c),deriv z (H_c c)}

def absolute : Ideal (S K) :=
  relative c ⊔ Ideal.span {deriv t (H_c c)}

def sectionIdeal : Ideal (S K) := Ideal.span {𝕏,relY c,relZ c}

omit [CharZero K] in
theorem sectionIdeal_eq : sectionIdeal c = RingHom.ker (singSection c) := by
  apply le_antisymm
  · rw [sectionIdeal,Ideal.span_le]
    intro f h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact section_x_zero c
    · exact section_y c
    · exact section_z c
  · intro f h
    obtain ⟨l,m,n,e⟩ := section_division c f
    rw [RingHom.mem_ker] at h
    rw [e,h,map_zero,zero_add]
    apply Ideal.add_mem
    · apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem absolute_le : absolute c ≤ RingHom.ker (singSection c) := by
  rw [absolute,relative,sup_le_iff,Ideal.span_le,Ideal.span_le]
  constructor
  · intro f h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact section_H_zero c
    all_goals exact section_dH_zero c _
  · intro f h
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ section_dH_zero c t

omit [CharZero K] in
theorem jacobian_mod (I : Ideal (S K)) (h : relative c ≤ I) :
    onJac (Ideal.Quotient.mkₐ K I) c := by
  rw [relative,Ideal.span_le] at h
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
    exact h (by simp)

theorem ker_le_radical : RingHom.ker (singSection c) ≤ (relative c).radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro I ⟨h,hp⟩ f hf
  letI : I.IsPrime := hp
  have hφ := through_section (Ideal.Quotient.mkₐ K I) c (jacobian_mod c I h) f
  rw [RingHom.mem_ker] at hf
  rw [hf,map_zero,map_zero,Ideal.Quotient.mkₐ_eq_mk] at hφ
  exact Ideal.Quotient.eq_zero_iff_mem.mp hφ

theorem common_radical :
    (relative c).radical = RingHom.ker (singSection c) ∧
    (absolute c).radical = RingHom.ker (singSection c) := by
  have h₁ := ker_le_radical c
  have h₂ : (relative c).radical ≤ (absolute c).radical := Ideal.radical_mono le_sup_left
  have h₃ := (RingHom.ker_isPrime (singSection c)).radical_le_iff.mpr (absolute_le c)
  exact ⟨le_antisymm (h₂.trans h₃) h₁,le_antisymm h₃ (h₁.trans h₂)⟩

omit [CharZero K] in
def quotientOfKernel (I : Ideal (S K)) (h : I = RingHom.ker (singSection c)) :
    (S K ⧸ I) ≃ₐ[K] O K :=
  (Ideal.quotientEquivAlgOfEq K h).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f:=singSection c) (g:=axis) (on_axis c))

def reducedRelative : (S K ⧸ (relative c).radical) ≃ₐ[K] O K :=
  quotientOfKernel c _ (common_radical c).1

def reducedAbsolute : (S K ⧸ (absolute c).radical) ≃ₐ[K] O K :=
  quotientOfKernel c _ (common_radical c).2

theorem reducedRelative_mk (f : S K) :
    reducedRelative c (Ideal.Quotient.mk _ f) = singSection c f := by
  rw [reducedRelative,quotientOfKernel,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk]
  rfl

theorem reducedAbsolute_mk (f : S K) :
    reducedAbsolute c (Ideal.Quotient.mk _ f) = singSection c f := by
  rw [reducedAbsolute,quotientOfKernel,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk]
  rfl

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
