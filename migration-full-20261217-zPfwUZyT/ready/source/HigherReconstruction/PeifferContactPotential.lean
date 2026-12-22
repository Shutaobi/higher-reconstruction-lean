import HigherReconstruction.PeifferContactProject
import HigherReconstruction.PeifferContactRoot

/-! # A split epimorphism of formal disks carrying one whole equation to a unit multiple of the other -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
namespace Split
universe u
variable {k I J U V : Type u} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype U] [DecidableEq U] [Fintype V]
  (A : Split k I J) (B : Split k U V)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200

variable (f : V ↪ J)
  (e : MvPowerSeries A.residual k ≃ₐ[k] MvPowerSeries B.residual k)
  (r : (MvPowerSeries B.residual k)ˣ)

theorem project_pairs :
    A.project B f e r (∑ j, X (A.y j) * X (A.w j)) =
      B.inc ((r : MvPowerSeries B.residual k)^2) * ∑ i, X (B.y i) * X (B.w i) := by
  rw [map_sum,Finset.mul_sum]
  have h : Finset.univ.map f ⊆ Finset.univ := Finset.subset_univ _
  rw [←Finset.sum_subset h,Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,project_y,project_w,map_pow,pow_two,mul_mul_mul_comm]
  · intro j _ hj
    have d : ¬ ∃ i, f i = j := fun ⟨i,p⟩ => hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,p⟩)
    rw [map_mul,A.project_drop B f e r d,zero_mul]

theorem project_potential (o : A.o.isSome = B.o.isSome)
    (h : e A.h = (r : MvPowerSeries B.residual k)^2 * B.h) :
    A.project B f e r A.potential = B.inc ((r : MvPowerSeries B.residual k)^2) * B.potential := by
  have q : A.project B f e r (quadratic k A.o) =
      B.inc ((r : MvPowerSeries B.residual k)^2) * quadratic k B.o :=
    A.motion_quad B (chooseSlot f) e _ o
  have a : A.project B f e r (A.inc A.h) = B.inc ((r : MvPowerSeries B.residual k)^2) * B.inc B.h := by
    rw [project_base,h,map_mul]
  change A.project B f e r ((∑ j, X (A.y j) * X (A.w j)) + quadratic k A.o + A.inc A.h) =
    B.inc ((r : MvPowerSeries B.residual k)^2) *
      ((∑ i, X (B.y i) * X (B.w i)) + quadratic k B.o + B.inc B.h)
  rw [map_add,map_add,project_pairs,q,a,mul_add,mul_add]

variable [CharZero k]
theorem onto_equation (roots : HHPrimitive.Block.RootCondition k)
    (o : A.o.isSome = B.o.isSome) (h : Contact A.h B.h) (g : V ↪ J) :
    ∃ (F : MvPowerSeries I k →ₐ[k] MvPowerSeries U k) (u : MvPowerSeries U k),
      Function.Surjective F ∧ IsUnit u ∧ F A.potential = u * B.potential ∧
      ∀ j, (¬∃ i, g i = j) → F (X (A.y j)) = 0 := by
  obtain ⟨φ,u,hu,m⟩ := h
  obtain ⟨t,ht⟩ := sqrt_unit roots u hu
  exact ⟨A.project B g φ t, B.inc u, A.onto B g φ t o, hu.map B.inc,
    by rw [← ht] at m ⊢; exact A.project_potential B g φ t o m,
    fun _ e => A.project_drop B g φ t e⟩

#print axioms onto_equation
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar

