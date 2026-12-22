import HROriginalKMD5GenericAmbientRegularDimension
import HigherReconstruction.D5GeoSupport
import Mathlib.RingTheory.Finiteness.Basic

/-! The literal relative Jacobian scheme is finite over the actual
formal disk.  We use its verified original reduction and the standard
module-finiteness criterion for a surjective algebra map with finitely
generated nil kernel. The latter is stated as an explicit input,
corresponding to current Mathlib's
Module.finite_of_surjective_of_ker_le_nilradical (not imported into the
pinned toolchain). The kernel condition, its reduction and finite
generation below all concern the actual original quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular HROriginalKMGenericGeometry
universe u

def FiniteOfFinitelyGeneratedNilKernel : Prop :=
  ∀ (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T),
      Module.Finite R T → Function.Surjective f →
      RingHom.ker f.toRingHom ≤ nilradical S →
      (RingHom.ker f.toRingHom).FG → Module.Finite R S

variable {K : Type u} [Field K] [CharZero K] (c : K)

abbrev OriginalD5RelativeJacobianRing := S K ⧸ Section.relative c

def actualD5RelativeJacobianDiskAlgebra :
    Algebra (Base K) (OriginalD5RelativeJacobianRing c) :=
  ((Ideal.Quotient.mk (Section.relative c)).comp Section.axis.toRingHom).toAlgebra

def actualD5RelativeJacobianDiskRead :
    letI := actualD5RelativeJacobianDiskAlgebra c
    OriginalD5RelativeJacobianRing c →ₐ[Base K] Base K := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  have h : Section.relative c ≤ RingHom.ker (singSection c) :=
    le_trans (show Section.relative c ≤ Section.absolute c from le_sup_left) (Section.absolute_le c)
  exact { Ideal.Quotient.lift (Section.relative c) (singSection c).toRingHom (fun x hx => h hx)
    with commutes' := Section.on_axis c }

theorem actualD5RelativeJacobianDiskRead_mk (x : S K) :
    actualD5RelativeJacobianDiskRead c (Ideal.Quotient.mk (Section.relative c) x) =
      singSection c x := rfl

theorem actualD5RelativeJacobianDiskRead_surjective :
    Function.Surjective (actualD5RelativeJacobianDiskRead c) := by
  intro a
  exact ⟨Ideal.Quotient.mk (Section.relative c) (Section.axis a), Section.on_axis c a⟩

theorem actualD5RelativeJacobianDiskRead_ker_nilradical :
    letI := actualD5RelativeJacobianDiskAlgebra c
    RingHom.ker (actualD5RelativeJacobianDiskRead c).toRingHom =
      nilradical (OriginalD5RelativeJacobianRing c) := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  let f := (actualD5RelativeJacobianDiskRead c).toRingHom
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hka : a ∈ (Section.relative c).radical := by
      rw [(Section.common_radical c).1]
      exact hx
    obtain ⟨n, hn⟩ := hka
    refine ⟨n, ?_⟩
    change ((Ideal.Quotient.mk (Section.relative c)) a)^n = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  · have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    change (⊥ : Ideal (OriginalD5RelativeJacobianRing c)).radical ≤ RingHom.ker f
    rw [← hp.radical]
    exact Ideal.radical_mono bot_le

theorem actualD5RelativeJacobian_finite_over_originalDisk
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (finiteNil : FiniteOfFinitelyGeneratedNilKernel.{u}) :
    letI := actualD5RelativeJacobianDiskAlgebra c
    Module.Finite (Base K) (OriginalD5RelativeJacobianRing c) := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  letI : IsNoetherianRing (S K) := (disk K).1
  letI : IsNoetherianRing (OriginalD5RelativeJacobianRing c) := isNoetherianRing_of_surjective (S K)
    (OriginalD5RelativeJacobianRing c) (Ideal.Quotient.mk (Section.relative c)) Ideal.Quotient.mk_surjective
  exact finiteNil (Base K) (OriginalD5RelativeJacobianRing c) (Base K)
    (actualD5RelativeJacobianDiskRead c) inferInstance (actualD5RelativeJacobianDiskRead_surjective c)
    (actualD5RelativeJacobianDiskRead_ker_nilradical c).le (IsNoetherian.noetherian _)

#print axioms actualD5RelativeJacobianDiskRead_mk
#print axioms actualD5RelativeJacobianDiskRead_surjective
#print axioms actualD5RelativeJacobianDiskRead_ker_nilradical
#print axioms actualD5RelativeJacobian_finite_over_originalDisk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
