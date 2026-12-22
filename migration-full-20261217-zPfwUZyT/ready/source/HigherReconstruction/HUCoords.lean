import HigherReconstruction.HUIndex
import HigherReconstruction.D5GeoDrop

/-!
# Translation about the actual singular section, with coefficient ring fixed
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Singular V Section Chart GenericDoubleRoot
open FiniteQuotient.Recognition.Periodic.Series
open scoped Classical
open MvPowerSeries (X C coeff constantCoeff)
universe u
variable {K : Type u} [Field K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



theorem axis_zero (a : O K) (n : ℕ) (d : Axis →₀ ℕ) (hd : d ≠ 0) :
    MvPowerSeries.coeff (splitIndex.symm (n,d)) (axis a) = 0 := by
  rw [axis,MvPowerSeries.coe_substAlgHom,MvPowerSeries.coeff_subst axisSubst]
  apply finsum_eq_zero_of_forall_eq_zero
  intro b
  have eb : b = Finsupp.single () (b ()) := by
    apply Finsupp.ext;intro i;cases i;simp
  rw [eb,Finsupp.prod_single_index (h:=fun _ : Unit => fun e : ℕ => 𝕋 ^ e) (pow_zero _),
    MvPowerSeries.coeff_X_pow,← support_t]
  have hn : splitIndex.symm (n,d) ≠ splitIndex.symm (b (),0) :=
    fun h => hd (congrArg Prod.snd (splitIndex.symm.injective h))
  rw [if_neg hn,smul_zero]

theorem coefficients_axis (a : O K) : coefficients (axis a) = C a := by
  apply MvPowerSeries.ext
  intro d
  by_cases h : d = 0
  · rw [h,MvPowerSeries.coeff_zero_C,MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_t]
  rw [MvPowerSeries.coeff_C,if_neg h]
  apply PowerSeries.ext
  intro n
  rw [coefficient,axis_zero a n d h,map_zero]

theorem retranslate (f : S K) : Local.center c (undo c f) = f := by
  apply Chart.composed_id (backward_subst c) (forward_subst c)
  intro i
  change Local.center c (backward c i) = X i
  rw [backward,map_sub,Local.center_X,Local.center_axis,forward,add_sub_cancel_right]

def centered : S K ≃+* S K where
  toFun := Local.center c
  invFun := undo c
  left_inv := undo_forward c
  right_inv := retranslate c
  map_add' := map_add _
  map_mul' := map_mul _

def chart : S K ≃+* CoeffRing K := (centered c).trans coefficients

theorem chart_at (f : S K) : chart c f = coefficients (Local.center c f) := rfl

theorem chart_axis (a : O K) : chart c (axis a) = C a := by
  rw [chart_at,Local.center_axis,coefficients_axis]

theorem chart_x : chart c 𝕏 = X Axis.x := by
  rw [chart_at,Local.center_x]
  exact coefficient_X .x

theorem chart_y : chart c (relY c) = X Axis.u := by
  rw [chart_at,Local.center_y]
  exact coefficient_X .u

theorem chart_z : chart c (relZ c) = X Axis.z := by
  rw [chart_at,Local.center_z]
  exact coefficient_X .z

theorem head (f : S K) : constantCoeff (chart c f) = singSection c f := by
  obtain ⟨a,b,d,h⟩ := section_division c f
  conv_lhs => rw [h]
  simp only [map_add,map_mul,chart_x,chart_y,chart_z,chart_axis,
    MvPowerSeries.constantCoeff_C,MvPowerSeries.constantCoeff_X,zero_mul,add_zero]

#print axioms coefficients_axis
#print axioms chart
#print axioms head

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

