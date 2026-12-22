import HROriginalKMPublishedCompletedClosedResidueScalar
import HigherReconstruction.D5GeoCompletedChartRank
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Nakayama over the actual original completed scalar R_c, with
reduction by the kernel of the actual residue c : R_c → K.
This is a statement about every finite R_c-module, not an
encoding or an assumption about higher direct images. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u v
variable {K : Type u} [Field K] [CharZero K] (c : K)
attribute [local instance] originalCompletedResidueTarget_local

theorem originalCompletedFiniteModule_zero_of_residue_quotient (M : Type v)
    [AddCommGroup M] [Module (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M]
    (h : Subsingleton (M ⧸ (RingHom.ker (residue c) • (⊤ : Submodule (Local.BaseRing c) M)))) :
    Subsingleton M := by
  let R := Local.BaseRing c
  let N : Submodule R M := ⊤
  have hmax : Subsingleton (M ⧸ (IsLocalRing.maximalIdeal R • N)) := by
    simpa only [R,N,originalCompletedClosedGroundRead_kernel c] using h
  have e : ∀ x : M, x ∈ IsLocalRing.maximalIdeal R • N :=
    (Submodule.Quotient.subsingleton_iff _).mp hmax
  have hN : N ≤ IsLocalRing.maximalIdeal R • N := fun x _ => e x
  have hx (x : M) : x = 0 :=
    nakayama N (show N.FG from Module.Finite.fg_top) hN x (show x ∈ (⊤ : Submodule R M) from trivial)
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

#print axioms originalCompletedFiniteModule_zero_of_residue_quotient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
