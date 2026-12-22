import HROriginalKMActualD5CompletedTargetDiskScalar
import HROriginalKMExactDiskParameter
import Mathlib.RingTheory.Flat.Basic

/-! The marked deformation of the actual central D5 ring is flat over
the literal power series disk: the verified ideals are principal and
the verified split scalar into the domain makes the module torsion-free.
Only the standard general theorem 0AUW (PID, torsion-free ⇒ flat) is
left as an explicit named input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular
universe u

def PrincipalDomainTorsionFreeFlat_0AUW : Prop :=
  ∀ (A M : Type u) [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M],
    (∀ I : Ideal A, ∃ a : A, I = Ideal.span {a}) →
    (∀ a : A, a ≠ 0 → Function.Injective (fun x : M => a • x)) →
    Module.Flat A M

variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem actualD5Target_flat_over_disk_of_tag0AUW
    (tag0AUW : PrincipalDomainTorsionFreeFlat_0AUW.{u}) (hDom : IsDomain (Local.BaseRing c)) :
    letI := (originalD5TargetDiskRead c).toAlgebra
    Module.Flat (Base K) (Local.BaseRing c) := by
  letI := (originalD5TargetDiskRead c).toAlgebra
  letI : IsDomain (Local.BaseRing c) := hDom
  apply tag0AUW (Base K) (Local.BaseRing c)
  · intro I
    by_cases hI : I = ⊥
    · exact ⟨0, by simp [hI]⟩
    · obtain ⟨n, hn⟩ := actualArcDisk_nonzero_ideal_power hI
      exact ⟨PowerSeries.X ^ n, hn⟩
  · intro a ha x y hxy
    change originalD5TargetDiskRead c a * x = originalD5TargetDiskRead c a * y at hxy
    have hne : originalD5TargetDiskRead c a ≠ 0 := by
      intro h
      apply ha
      exact (originalD5TargetDiskRead_injective c) (h.trans (map_zero _).symm)
    exact mul_left_cancel₀ hne hxy

#print axioms actualD5Target_flat_over_disk_of_tag0AUW
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
