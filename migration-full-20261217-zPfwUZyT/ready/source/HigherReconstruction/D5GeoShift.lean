import HigherReconstruction.D5GeoAxis

/-!
# Division by the actual section

The translation is along formal series in t of constant term zero.
The inverse substitution is verified on *all* formal series.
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

omit [CharZero K]
local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)
variable (c : K)

def relY : S K := 𝕐 - (b1 C 𝕋 c)^2
def relZ : S K := ℤz - b3 C 𝕋 c * b4 C 𝕋 c * b5 C 𝕋 c

def disp : V → O K := fun i => if i = t then 0 else sectionVars c i

def forward (i : V) : S K := X i + axis (disp c i)
def backward (i : V) : S K := X i - axis (disp c i)

theorem axis_const (a : O K) : constantCoeff (axis a) = PowerSeries.constantCoeff a := by
  have h := axis_coeff a 0
  rw [Finsupp.single_zero,MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact h

theorem disp_const (i : V) : PowerSeries.constantCoeff (disp c i) = 0 := by
  simp only [disp]
  split
  · exact map_zero _
  · exact isNilpotent_iff_eq_zero.mp ((section_canSubst c).const_coeff i)

theorem forward_subst : HasSubst (forward c) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  rw [forward,map_add,axis_const,disp_const,MvPowerSeries.constantCoeff_X,zero_add]

theorem backward_subst : HasSubst (backward c) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  rw [backward,map_sub,axis_const,disp_const,MvPowerSeries.constantCoeff_X,sub_zero]

def undo : S K →ₐ[K] S K := substAlgHom (backward_subst c)

theorem undo_X (i : V) : undo c (X i) = backward c i :=
  MvPowerSeries.substAlgHom_X (backward_subst c) i

theorem undo_axis (a : O K) : undo c (axis a) = axis a :=
  Chart.composed axisSubst (backward_subst c) axisSubst
    (fun _ => by change undo c 𝕋 = 𝕋; simp [undo_X,backward,disp]) a

theorem undo_forward (f : S K) :
    undo c (substAlgHom (R:=K) (forward_subst c) f) = f := by
  apply Chart.composed_id (forward_subst c) (backward_subst c)
  intro i
  change undo c (forward c i) = X i
  rw [forward,map_add,undo_X,undo_axis,backward,sub_add_cancel]

theorem axis_root (a b d e f : ℤ) : axis (rootCore PowerSeries.C PowerSeries.X c a b d e f) =
    rootCore C 𝕋 c a b d e f := by
  have h : (axis (K:=K)).toRingHom.comp PowerSeries.C = C := by
    apply RingHom.ext
    exact axis_C
  change axis.toRingHom _ = _
  rw [map_rootCore,h,show axis.toRingHom PowerSeries.X = 𝕋 from axis_X]

theorem backward_y : backward c y = relY c := by
  simp only [backward,disp,reduceCtorEq,if_false,sectionVars,relY,b1,map_pow,axis_root]

theorem backward_z : backward c z = relZ c := by
  simp only [backward,disp,reduceCtorEq,if_false,sectionVars,relZ,b3,b4,b5,map_mul,axis_root]

theorem backward_section (i : V) (hi : i ≠ t) :
    singSection c (backward c i) = 0 := by
  rw [backward,map_sub,on_axis,singSection_X,disp,if_neg hi,sub_self]

theorem section_y : singSection c (relY c) = 0 := section_y_minus_b1_zero c
theorem section_z : singSection c (relZ c) = 0 := by
  rw [← backward_z,backward_section c z (by decide)]

theorem section_division (f : S K) :
    ∃ l m n : S K, f = axis (singSection c f) + 𝕏*l + relY c*m + relZ c*n := by
  obtain ⟨a,l,m,n,h⟩ := division (substAlgHom (R:=K) (forward_subst c) f)
  have e := congrArg (undo c) h
  rw [undo_forward,map_add,map_add,map_add,undo_axis,map_mul,map_mul,map_mul,
    undo_X,undo_X,undo_X,backward_y,backward_z,
    show backward c x = 𝕏 by simp [backward,disp,sectionVars]] at e
  have he : singSection c f = a := by
    rw [e,map_add,map_add,map_add,on_axis,map_mul,map_mul,map_mul,section_x_zero,
      section_y,section_z,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero]
  exact ⟨undo c l,undo c m,undo c n,he.symm ▸ e⟩

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
