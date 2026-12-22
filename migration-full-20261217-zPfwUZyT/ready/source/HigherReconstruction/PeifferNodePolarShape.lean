import HigherReconstruction.PeifferNodePolar

/-! # The precise split profile in the original directions of the target -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalCoordinateErasure
open Characteristic.K Characteristic.K.Axis.Residual
open HExt.Polar
universe u
variable {k I J : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J]
set_option maxHeartbeats 1000000

omit [Field k] [CharZero k] in
theorem single_pair {y' w : J → I} {o : Option I}
    (P : Coordinates y' w o) (dim : Fintype.card I = 4)
    (h : Fintype.card (Small.Rest (Characteristic.K.Axis.Residual.axes y' w o)) = 1)
    (ho : o.isSome = true) : Fintype.card J = 1 := by
  obtain _|a := o
  · contradiction
  obtain ⟨j⟩ := pair_exists dim h
  obtain ⟨r,_⟩ := Fintype.card_eq_one_iff.mp h
  have out := r.property
  rw [mem_axes] at out
  have e : Function.Injective (label I a (y' j) (w j) r.1) :=
    label_inj (fun g => P.noLeft j (congrArg some g)) (fun g => P.noRight j (congrArg some g))
      (P.apart _ _) (fun g => out (.inl ⟨j,g⟩)) (fun g => out (.inr (.inl ⟨j,g⟩)))
      (fun g => out (.inr (.inr (congrArg some g))))
  have t := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨e,by simp [dim,Axes,Space,Plane,Line]⟩
  refine Fintype.card_eq_one_iff.mpr ⟨j,fun l => ?_⟩
  obtain ⟨x,g⟩ := t.surjective (y' l)
  rcases x with _|(_|(_|⟨⟨⟩⟩))
  · exact (P.noLeft l (congrArg some g.symm)).elim
  · exact P.left g.symm
  · exact (P.apart l j g.symm).elim
  · exact (out (.inl ⟨l,g⟩)).elim

variable (A : Data k I J)
def restSet := (Finset.univ : Finset I).filter
  fun j => j ∉ Characteristic.K.Axis.Residual.axes A.y A.w A.o

theorem omitted_exact (u : A.h = 0) : A.T = restSet A := by
  have sub : A.T ⊆ restSet A := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun r => A.coord.axes_off A.omitted.1 r hi⟩
  have hfix (i : I) (hi : i ∈ Characteristic.K.Axis.Residual.axes A.y A.w A.o) :
      erase (restSet A) (X i : MvPowerSeries I k) = X i := by
    simp [restSet,hi]
  refine Finset.eq_of_subset_of_card_le sub
    (A.omitted.2 AlgEquiv.refl 1 A.potential _ isUnit_one (by simp) ?_)
  change erase (restSet A) (splitF A.y A.w A.o A.h) = _
  rw [Data.potential,splitF,u,map_zero,add_zero,map_add,map_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by
      rw [map_mul,hfix _ (left_ax j),hfix _ (right_ax j)])
  · cases e : A.o with
    | none => exact map_zero _
    | some i => rw [HExt.Polar.quadratic,map_mul,hfix _ (sq_ax e.symm)]

def Profile : Prop :=
  Fintype.card A.residual = 1 ∧ A.o.isSome = true ∧ Fintype.card J = 1 ∧
  A.h = 0 ∧ A.T = restSet A

theorem profile (dim : Fintype.card I = 4) (u : A.h = 0)
    (r : Fintype.card A.residual = 1) (e : A.o.isSome = true) : Profile A :=
  ⟨r,e,single_pair A.coord dim r e,u,omitted_exact A u⟩

#print axioms single_pair
#print axioms omitted_exact
#print axioms profile
end HigherReconstruction.ResidueDual.Node.Chart

