import HigherReconstruction.DiagonalSelectedTwFlowCoordinates
/-!
# Maximal omitted axes under restriction and coefficient extension
Project only the unknown rows of a logarithmic field. The projection is
linear over the shared coefficient field, not a field homomorphism.
Only one factor in every product may be an arbitrary larger-field row.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalDiagonalHessian
open ContactDescent.Small
variable {I k h L : Type} [Field k] [Field h] [Field L]
  (e : L →+* k) (ι : L →+* h)
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5800

structure Project where
  p : h →+ k
  base : ∀ u, p (ι u) = e u
  mul : ∀ x u, p (x * ι u) = p x * e u

theorem project : Nonempty (Project e ι) := by
  letI : Algebra L h := ι.toAlgebra
  let j : L →ₗ[L] h := Algebra.linearMap L h
  obtain ⟨r,hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ι.injective)
  have right (u : L) : r (ι u) = u := LinearMap.congr_fun hr u
  refine ⟨⟨e.toAddMonoidHom.comp r.toAddMonoidHom,fun u => congrArg e (right u),?_⟩⟩
  intro x u
  change e (r (x * ι u)) = e (r x) * e u
  have h : r (ι u * x) = u * r x := by
    change r (u • x) = u • r x
    exact map_smul r u x
  rw [mul_comm x,h,map_mul,mul_comm]

namespace Project
variable {e ι} (p : Project e ι)
def apply : P h I →+ P k I where
  toFun f m := p.p (coeff m f)
  map_zero' := by
    ext d
    change p.p (coeff d (0 : P h I)) = coeff d (0 : P k I)
    simp
  map_add' f g := by
    ext d
    change p.p (coeff d (f+g)) = p.p (coeff d f) + p.p (coeff d g)
    rw [map_add,map_add]

theorem coeff_apply (u : P h I) (m : I →₀ ℕ) :
    coeff m (p.apply u) = p.p (coeff m u) := rfl

theorem series (f : P L I) :
    p.apply (MvPowerSeries.map ι f) = MvPowerSeries.map e f := by
  ext d
  rw [coeff_apply,coeff_map,coeff_map,p.base]

theorem one : p.apply (1 : P h I) = 1 := by
  simpa only [map_one] using p.series (1 : P L I)

theorem right (x : P h I) (f : P L I) :
    p.apply (x * MvPowerSeries.map ι f) = p.apply x * MvPowerSeries.map e f := by
  classical
  ext d
  rw [coeff_apply,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_map,coeff_map,coeff_apply,p.mul]

end Project

variable [Fintype I] [DecidableEq I]

theorem unchanged_erase {T : Finset I} {f : P L I}
    (h : erase T (MvPowerSeries.map e f) = MvPowerSeries.map e f) :
    erase T (MvPowerSeries.map ι f) = MvPowerSeries.map ι f := by
  rw [erase_map] at h ⊢
  rw [series_injective e h]

theorem relation (f : P L I) (p : Project e ι)
    (a : P h I) (D : FieldD h I)
    (logF : D (MvPowerSeries.map ι f) = a * MvPowerSeries.map ι f) :
    (-p.apply a) * MvPowerSeries.map e f +
      ∑ i, p.apply (D (X i)) * coordDeriv (R:=k) i (MvPowerSeries.map e f) = 0 := by
  rw [from_coordinates] at logF
  have y := congrArg p.apply logF
  rw [map_sum,p.right] at y
  simp only [partial_map,p.right] at y ⊢
  rw [y,neg_mul,neg_add_cancel]

theorem preserve [CharZero k] [CharZero h] {T : Finset I} (f : P L I)
    (m : Flow.Maximal T (MvPowerSeries.map e f)) :
    Flow.Maximal T (MvPowerSeries.map ι f) := by
  by_contra ha
  obtain ⟨i,hi,D,dx,a,hd⟩ := gain (unchanged_erase e ι m.1) ha
  obtain ⟨p⟩ := project e ι
  have tg : constantCoeff (p.apply (D (X i))) = 0 :=
    Flow.maximality i m (-(p.apply a)) (fun j => p.apply (D (X j)))
      (relation e ι f p a D hd) hi
  rw [dx,p.one,map_one] at tg
  exact one_ne_zero tg

#print axioms project
#print axioms Project.series
#print axioms Project.right
#print axioms relation
#print axioms preserve
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
end
