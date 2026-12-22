import HigherReconstruction.FZSpecial

/-!
# Generator-level test for equality with reduction on every even element
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2100000

namespace Fibre
variable {T : Type u} [Ring T] [Algebra K T]

theorem on_coeff (r : Disk.Quot c →ₐ[K] T)
    (ht : r (algebraMap (Base K) (Disk.Quot c) (Disk.t : Base K)) = 0) (s : Base K) :
    r (algebraMap (Base K) (Disk.Quot c) s) =
      algebraMap K T (PowerSeries.constantCoeff s) := by
  have m : PowerSeries.X ∣ s - PowerSeries.C (PowerSeries.constantCoeff s) := by
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
  obtain ⟨a,ha⟩ := m
  rw [←r.commutes]
  change _ = r (algebraMap (Base K) (Disk.Quot c)
    (PowerSeries.C (PowerSeries.constantCoeff s)))
  rw [←sub_eq_zero,←map_sub,←map_sub,ha,map_mul,map_mul]
  exact (congrArg (· * r (algebraMap (Base K) (Disk.Quot c) a)) ht).trans (zero_mul _)

theorem ext (f g : Disk.Quot c →ₐ[K] T)
    (ft : f (algebraMap (Base K) (Disk.Quot c) (Disk.t : Base K)) = 0)
    (gt : g (algebraMap (Base K) (Disk.Quot c) (Disk.t : Base K)) = 0)
    (he : ∀ i, f (Disk.vertex (Weyl.diskArc c) i) = g (Disk.vertex (Weyl.diskArc c) i))
    (ha : ∀ a, f (Disk.standard (Weyl.diskArc c) a) = g (Disk.standard (Weyl.diskArc c) a)) :
    f = g := by
  letI : Algebra (Base K) T := Algebra.compHom T
    (PowerSeries.constantCoeff : Base K →+* K)
  let f' : Disk.Quot c →ₐ[Base K] T :=
    { toRingHom := f.toRingHom, commutes' := on_coeff f ft }
  let g' : Disk.Quot c →ₐ[Base K] T :=
    { toRingHom := g.toRingHom, commutes' := on_coeff g gt }
  have h := (disk_ordinary c).ext f' g' he ha
  exact AlgHom.ext fun x => DFunLike.congr_fun h x

end Fibre
#print axioms Fibre.on_coeff
#print axioms Fibre.ext
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

