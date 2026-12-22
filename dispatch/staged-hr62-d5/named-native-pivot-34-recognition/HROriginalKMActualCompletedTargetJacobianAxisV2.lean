import HigherReconstruction.D5GeoRegularPair
import HigherReconstruction.D5GeoSupport
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Descend the existing absolute Jacobian radical to the literal
completed contraction target. Its reduced Jacobian cut is the
original K[[t]] section, with the original quotient map and read,
not just an isomorphism of some ambient cuts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

abbrev actualD5TargetQuotient : S K →+* Local.BaseRing c :=
  Ideal.Quotient.mk (Local.equation c)

def actualD5TargetAxisRead : Local.BaseRing c →+* O K := by
  apply Ideal.Quotient.lift (Local.equation c) (singSection c).toRingHom
  have h : Local.equation c ≤ RingHom.ker (singSection c) := by
    rw [Local.equation, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact section_H_zero c
  intro f hf
  exact h hf

theorem actualD5TargetAxisRead_mk (f : S K) :
    actualD5TargetAxisRead c (actualD5TargetQuotient c f) = singSection c f := rfl

theorem actualD5TargetAxisRead_surjective : Function.Surjective (actualD5TargetAxisRead c) := by
  intro a
  refine ⟨actualD5TargetQuotient c (Section.axis a), ?_⟩
  exact (actualD5TargetAxisRead_mk c (Section.axis a)).trans (Section.on_axis c a)

theorem actualD5TargetAxisRead_kernel_comap :
    Ideal.comap (actualD5TargetQuotient c) (RingHom.ker (actualD5TargetAxisRead c)) =
      RingHom.ker (singSection c) := by
  ext f
  change actualD5TargetAxisRead c (actualD5TargetQuotient c f) = 0 ↔ singSection c f = 0
  rw [actualD5TargetAxisRead_mk]

def actualD5TargetAbsoluteJacobian : Ideal (Local.BaseRing c) :=
  Ideal.map (actualD5TargetQuotient c) (Section.absolute c)

theorem actualD5TargetAbsoluteJacobian_radical :
    (actualD5TargetAbsoluteJacobian c).radical = RingHom.ker (actualD5TargetAxisRead c) := by
  let q := actualD5TargetQuotient c
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hqk : Ideal.comap q (⊥ : Ideal (Local.BaseRing c)) = Local.equation c := by
    ext f
    change q f = 0 ↔ f ∈ Local.equation c
    exact Ideal.Quotient.eq_zero_iff_mem
  have hle : Local.equation c ≤ Section.absolute c := by
    refine le_trans ?_ (show Section.relative c ≤ Section.absolute c from le_sup_left)
    rw [Local.equation, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  apply Ideal.comap_injective_of_surjective q hq
  change Ideal.comap q (Ideal.map q (Section.absolute c)).radical =
    Ideal.comap q (RingHom.ker (actualD5TargetAxisRead c))
  calc
    _ = (Section.absolute c).radical := by
      rw [Ideal.comap_radical, Ideal.comap_map_of_surjective q hq, hqk, sup_eq_left.mpr hle]
    _ = RingHom.ker (singSection c) := (Section.common_radical c).2
    _ = _ := (actualD5TargetAxisRead_kernel_comap c).symm

def actualD5TargetReducedAbsoluteJacobianEquiv :
    (Local.BaseRing c ⧸ (actualD5TargetAbsoluteJacobian c).radical) ≃+* O K :=
  (Ideal.quotEquivOfEq (actualD5TargetAbsoluteJacobian_radical c)).trans
    (RingHom.quotientKerEquivOfSurjective (actualD5TargetAxisRead_surjective c))

#print axioms actualD5TargetAxisRead
#print axioms actualD5TargetAxisRead_surjective
#print axioms actualD5TargetAxisRead_kernel_comap
#print axioms actualD5TargetAbsoluteJacobian_radical
#print axioms actualD5TargetReducedAbsoluteJacobianEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
