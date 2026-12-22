import HigherReconstruction.D5GeoDiskMatrix

/-!
# Lift a prescribed labelled odd corner, keeping the specialization and unit fixed
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
open Odd
universe u
variable {K P W : Type u} [Field K] [Ring P] [Algebra K P] [Ring W] [Algebra K W]
set_option maxHeartbeats 1400000


namespace Moment.Disk
open GenericDoubleRoot Singular
open Ordered ResidueDual ResidueDual.Series Transfer
attribute [local instance] Ordered.scalars tower
variable {c : K} {W' : Type u} [Ring W'] [Algebra K W']
    {D : Diagram (0 : Weyl.Vec K) P} {U : Fold K (Quot c) W} {Y : Fold K P W'}
    {ρ : Fold.Special U Y}


theorem fixed_image (p : Presented D) (h : MOV.Hilbert D)
    (d : ρ.Realizes (parameter c)) (onto : Function.Surjective ρ.f)
    (mark : ρ.f (second c) = D.E 1) (row : Odd.Row K (second c))
    (v : W'ˣ) (odd : v.val ∈ Y.B) (comm : Y.i (D.E 1) * v.val = v.val * Y.i (D.E 1)) :
    ∃ w : W, w ∈ U.B ∧ Supported (U.i (second c)) w ∧
      ρ.r w = Y.i (D.E 1) * v.val ∧ Nonempty (OddUnit Y (D.E 1) (ρ.r w)) ∧
      Module.finrank K ((U.sandwiches w).map ρ.r.toLinearMap) = 49 := by
  have reg : ∀ y, second c*y=y → parameter c*y=0 → y=0 :=
    fun y hy hz => row.regular y hy (by rw [parameter_apply] at hz;exact hz)
  have hj : Y.i (ρ.f (second c))*v.val=v.val*Y.i (ρ.f (second c)) := by rw [mark,comm]
  obtain ⟨w,wo,sw,hw⟩ := d.lift_shift (second c) (second_square c) reg v odd hj
  have r := Fold.image_dim ρ.r ρ.f onto ρ.square w v odd _ hw
  rw [mark] at hw r
  exact ⟨w,wo,sw,hw,by rw [hw]; exact ⟨Y.specialUnit _ (D.idem 1) v odd comm⟩,
    r.trans (special_counts p h).2.2.2⟩

attribute [local instance] disk_finite fibre

theorem fixed_generator (p : Presented D) (h : MOV.Hilbert D)
    (d : ρ.Realizes (parameter c)) (onto : Function.Surjective ρ.f)
    (mark : ρ.f (second c) = D.E 1) (row : Odd.Row K (second c))
    (rank : Fintype.card (build (separated c)).I ≤ 49)
    (v : W'ˣ) (odd : v.val ∈ Y.B) (comm : Y.i (D.E 1) * v.val = v.val * Y.i (D.E 1))
    (ar : Odd.Dual U) :
    ∃ w : W, Nonempty (OddUnit U (second c) w) ∧
      ρ.r w = Y.i (D.E 1) * v.val ∧ U.B = U.sandwiches w ∧
      Module.finrank K ((U.sandwiches w).map ρ.r.toLinearMap) = 49 := by
  obtain ⟨w,wo,sw,fix,⟨g⟩,hw⟩ := fixed_image p h d onto mark row v odd comm
  have detect (z : Quot c) (hz : IsUnit (ρ.f z)) : IsUnit z := by
    apply unit_of_special ρ.f onto _ z hz
    intro x
    rw [d.ker_even]
    exact exists_congr fun y => by rw [parameter_apply]
  have k : OddUnit Y (ρ.f (second c)) (ρ.r w) := mark.symm ▸ g
  refine ⟨w,Fold.lift_unit (second_square c) detect wo sw k,fix,
    le_antisymm ?_ (Fold.inside wo),hw⟩
  exact ar.generate (separated c) d wo (by rwa [hw])

#print axioms fixed_image
#print axioms fixed_generator
end Moment.Disk

end HigherReconstruction.D5Contact.Formal.Geometry

