import HigherReconstruction.D5GeoProjection
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Kernel of the linear substitution on complete power series

Statements here are for arbitrary f, so the hyperplane section
identification is independent of the geometry and of determinacy.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Surface
open Singular Chart
open MvPowerSeries (X C monomial)
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)

local notation "𝔞" => vars K
local notation "𝕁" => jac (surf : Ring3 K)
local notation "𝕋" => (X V.t : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "𝕏" => (X V.x : S K)

omit [CharZero K]
open MvPowerSeries (HasSubst substAlgHom)
local instance : Fintype V := Fintype.ofList [V.t,V.y,V.z,V.x] (by intro i; cases i <;> simp)
variable (a b d : K)

def slope : S K := C a * 𝕏 + C b * 𝕐 + C d * ℤz
def solved : S K := 𝕋 - slope a b d

def move (i : V) : S K := if i = V.t then 𝕋 + slope a b d else X i

theorem move_subst : HasSubst (move a b d) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i; cases i <;> simp [move,slope]

def shift : S K →ₐ[K] S K := substAlgHom (move_subst a b d)

theorem shift_X (i : V) : shift a b d (X i) = move a b d i :=
  MvPowerSeries.substAlgHom_X (move_subst a b d) i

theorem constants {ι τ : Type*} (e : MvPowerSeries ι K →ₐ[K] MvPowerSeries τ K)
    (r : K) : e (C r) = C r := e.commutes r

theorem shift_inc (g : Ring3 K) : shift a b d (inc g) = inc g := by
  apply Chart.composed inc_subst (move_subst a b d) inc_subst
  intro i; change shift a b d (inclusion i) = inclusion i
  cases i <;> simp [inclusion,shift_X,move]

theorem shift_back (f : S K) : shift (-a) (-b) (-d) (shift a b d f) = f := by
  apply Chart.composed_id (move_subst a b d) (move_subst (-a) (-b) (-d))
  intro i; change shift (-a) (-b) (-d) (move a b d i) = X i
  cases i <;> simp [move,slope,shift_X,constants]
  ring

theorem eliminate_shift (f : S K) : cut 0 0 0 (shift a b d f) = cut a b d f := by
  apply Chart.composed (move_subst a b d) (hyper_subst 0 0 0) (hyper_subst a b d)
  intro i; change cut 0 0 0 (move a b d i) = hyper a b d i
  cases i <;> simp [move,slope,cut_X,hyper,constants]

theorem solved_cut : cut a b d (solved a b d) = 0 := by
  simp [solved,slope,cut_X,hyper,constants]

theorem plane_division (f : S K) : solved a b d ∣ f - inc (cut a b d f) := by
  obtain ⟨g,hg⟩ := parameter_division (shift a b d f)
  have e := congrArg (shift (-a) (-b) (-d)) hg
  rw [map_sub,shift_back,eliminate_shift,shift_inc,map_mul,shift_X,
    show move (-a) (-b) (-d) V.t = solved a b d by simp [move,solved,slope];ring] at e
  exact ⟨_,e⟩

theorem plane_kernel : RingHom.ker (cut a b d) = Ideal.span {solved a b d} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [Ideal.mem_span_singleton]
    have e := plane_division a b d f
    rwa [hf,map_zero,sub_zero] at e
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,solved_cut]

def descend (f : S K) : S K →ₐ[K] (Ring3 K ⧸ Ideal.span {cut a b d f}) :=
  (Ideal.Quotient.mkₐ K _).comp (cut a b d)

theorem descend_surj (f : S K) : Function.Surjective (descend a b d f) := by
  intro q
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨inc w,by rw [descend,AlgHom.comp_apply,cut_inc,Ideal.Quotient.mkₐ_eq_mk]⟩

theorem descend_ker (f : S K) :
    RingHom.ker (descend a b d f) = Ideal.span {solved a b d} ⊔ Ideal.span {f} := by
  rw [← plane_kernel]
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker,descend,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hg
    obtain ⟨w,hw⟩ := hg
    have h₁ : g-f*inc w ∈ RingHom.ker (cut a b d) := by
      rw [RingHom.mem_ker,map_sub,map_mul,cut_inc,hw,sub_self]
    have h₂ : f*inc w ∈ Ideal.span ({f} : Set (S K)) := Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,h₁,_,h₂,sub_add_cancel _ _⟩
  · rw [sup_le_iff,Ideal.span_singleton_le_iff_mem]
    constructor
    · intro g hg
      rw [RingHom.mem_ker] at hg
      rw [RingHom.mem_ker,descend,AlgHom.comp_apply,hg,map_zero]
    · rw [RingHom.mem_ker,descend,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
