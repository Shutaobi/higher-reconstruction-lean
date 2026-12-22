import D5GeoKMLocalizedActualGraphCut
import Mathlib.RingTheory.Ideal.Maps

/-! For a fixed original dense read and its ordinary localization
into the *same target ring*, the local graph ideal is exactly the
extended original kernel. In particular this statement makes no
assertion about recalculating a kernel after nonflat base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut

universe u v
variable {A : Type u} [CommRing A] {T : Type v} [CommRing T]

theorem fixed_dense_read_localization_kernel_map (f : A →+* T) (d : A)
    (g : Localization.Away d →+* T) (h : g.comp (algebraMap A (Localization.Away d)) = f) :
    RingHom.ker g = (RingHom.ker f).map (algebraMap A (Localization.Away d)) := by
  let a : A →+* Localization.Away d := algebraMap A (Localization.Away d)
  let I := (RingHom.ker f).map a
  change RingHom.ker g = I
  apply le_antisymm
  · intro z hz
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (S := Localization.Away d) d z
    have hr : g (a x) = f x := DFunLike.congr_fun h x
    have hk : f x = 0 := by
      rw [← hr]
      change g (algebraMap A (Localization.Away d) x) = 0
      rw [← hx, map_mul, RingHom.mem_ker.mp hz, zero_mul]
    have hxI : a x ∈ I := Ideal.mem_map_of_mem a (RingHom.mem_ker.mpr hk)
    change algebraMap A (Localization.Away d) x ∈ I at hxI
    rw [← hx, mul_comm] at hxI
    exact (Ideal.unit_mul_mem_iff_mem I ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).pow n)).mp hxI
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change g (a x) = 0
    exact (DFunLike.congr_fun h x).trans (RingHom.mem_ker.mp hx)

#print axioms fixed_dense_read_localization_kernel_map

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
