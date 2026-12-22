import HigherReconstruction.OddRoofPolyOrdered
/-! An exterior coefficient in a fixed joint degree admits only a
finite family of period powers. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


theorem basis_filter {J V : Type} [AddCommGroup V] [Module k V]
    (B : Module.Basis J k V) (L : Module.End k V) (p : J → Prop) [DecidablePred p]
    (basis : ∀ j : J, L (B j) = if p j then B j else 0)
    {x : V} (h : L x = x) {j : J} (hn : B.repr x j ≠ 0) : p j := by
  classical
  by_contra bad
  have eq : (B.coord j).comp L = 0 := by
    apply B.ext
    intro i
    rw [LinearMap.comp_apply,basis,LinearMap.zero_apply]
    split
    · rename_i hi
      rw [Module.Basis.coord_apply,Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun e => bad (e.symm ▸ hi))
    rw [map_zero]
  have he := LinearMap.congr_fun eq x
  rw [LinearMap.comp_apply,h,LinearMap.zero_apply] at he
  exact hn he

variable [Fintype I] [DecidableEq I] [CharZero k] (z : Labels I)
  {x : Exterior k I} {b : ℤ × Finset I} {d : ℤ} {q : ℕ}

theorem joint_total_support (h : x ∈ piece k I d) (e : (joint z k).repr x b ≠ 0) :
    2*b.1+b.2.card=d :=
  basis_filter (joint z k) (take k I d)
    (fun t : ℤ × Finset I => 2*t.1+t.2.card=d)
    (fun t => take_piece _ (joint_total z t))
    (by rw [take_piece _ h,if_pos rfl]) e

theorem joint_width_support (h : x ∈ exactX k I q) (e : (joint z k).repr x b ≠ 0) :
    b.2.card=q :=
  basis_filter (joint z k) ((evenLayers k I).project q)
    (fun t : ℤ × Finset I => t.2.card=q)
    (fun t => Layers.project_slice _ _ (show joint z k t ∈
        (evenLayers k I).slice t.2.card from joint_width z t))
    (by rw [Layers.project_slice _ _ (show x ∈ (evenLayers k I).slice q from h),if_pos rfl]) e

abbrev basisKey (d : ℤ) (T : Finset I) : ℤ × Finset I := ((d-(T.card:ℤ))/2,T)

omit [Fintype I] [DecidableEq I] in
theorem basisKey_unique (h : 2*b.1+b.2.card = d) : basisKey d b.2 = b := by
  apply Prod.ext
  · change (d-(b.2.card:ℤ))/2 = b.1
    omega
  rfl

def synth (d : ℤ) (v : ℤ × Finset I → k) : Exterior k I :=
  ∑ T : Finset I, v (basisKey d T) • joint z k (basisKey d T)

theorem synth_apply (v : ℤ × Finset I → k) (h : ∀ y, v y ≠ 0 → 2*y.1+y.2.card=d) :
    (joint z k).repr (synth z d v) b = v b := by
  classical
  rw [synth,map_sum,Finsupp.finset_sum_apply,Finset.sum_eq_single_of_mem b.2 (mem_univ _),
    map_smul,Module.Basis.repr_self,Finsupp.smul_apply]
  · by_cases e : basisKey d b.2 = b
    · rw [e,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    rw [Finsupp.single_eq_of_ne (Ne.symm e),smul_zero]
    exact (Classical.byContradiction (fun hn : v b ≠ 0 => e (basisKey_unique (h b hn)))).symm
  intro T _ ne
  rw [map_smul,Module.Basis.repr_self,Finsupp.smul_apply,
    Finsupp.single_eq_of_ne (show b ≠ basisKey d T from fun e => ne (congrArg Prod.snd e).symm),
    smul_zero]

theorem synth_mem (v : ℤ × Finset I → k) (h : ∀ y, v y ≠ 0 → 2*y.1+y.2.card=d) :
    synth z d v ∈ piece k I d := by
  apply Submodule.sum_mem
  intro T _
  by_cases e : v (basisKey d T) = 0
  · rw [e,zero_smul];exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have g := joint_total (k:=k) z (basisKey d T)
  rwa [h _ e] at g

#print axioms basis_filter
#print axioms joint_total_support
#print axioms joint_width_support
#print axioms basisKey_unique
#print axioms synth_apply
#print axioms synth_mem
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
