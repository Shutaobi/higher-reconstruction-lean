import HigherReconstruction.PeifferNodeDifferential
import HigherReconstruction.PeifferNodeChain

/-! # The actual primewise localized-square locus has dimension exactly one -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Sing
open D5Contact.Formal.Geometry.Height PowerSeries Division FiniteQuotient IsLocalRing
universe u
variable {k : Type u} [Field k]
set_option maxHeartbeats 1100000
attribute [local instance] fixed_local

theorem equation_nonzero : F k ≠ 0 := by
  intro h
  have e := u_component (k:=k)
  rw [h,map_zero,eq_neg_iff_add_eq_zero,zero_add] at e
  have z := congrArg constantCoeff e
  rw [constantCoeff_C,map_zero] at z
  have g := congrArg constantCoeff z
  rw [constantCoeff_C,map_zero] at g
  exact X_ne_zero g

variable [NeZero (2:k)]
def toNode (k : Type u) [Field k] [NeZero (2:k)] : Ambient k →+* Fixed k :=
  (hypersurface k).toRingHom.comp (π X)

theorem toNode_surj : Function.Surjective (toNode k) :=
  (hypersurface k).surjective.comp Ideal.Quotient.mk_surjective

theorem toNode_kernel : RingHom.ker (toNode k) = Ideal.span {F k} := by
  ext x
  rw [RingHom.mem_ker]
  change hypersurface k (π X x) = 0 ↔ _
  rw [map_eq_zero_iff _ (hypersurface k).injective,π,Ideal.Quotient.eq_zero_iff_mem]
  rfl

def above (p : Ideal (Fixed k)) : Ideal (Ambient k) := Ideal.comap (toNode k) p
theorem above_equation (p : Ideal (Fixed k)) : F k ∈ above p :=
  (Ideal.ker_le_comap (toNode k) (K:=p)) (by rw [toNode_kernel];exact Ideal.subset_span rfl)

def Bad (k : Type u) [Field k] [NeZero (2:k)] : Set (Ideal (Fixed k)) :=
  {p | At (above p) ((above p)^2) (F k)}

theorem bad_iff {p : Ideal (Fixed k)} (hp : p.IsPrime) :
    p ∈ Bad k ↔ p ∈ (reflection k).singular := by
  rw [Bad,Set.mem_setOf,above,criterion (hp.comap (toNode k)) (above_equation p)]
  rw [Ideal.mem_comap,Ideal.mem_comap,show toNode k (C X) = _ from on_u,
    show toNode k (C (C X)) = _ from on_v]
  rfl

theorem on_axis {p : Ideal (Fixed k)} (hp : p.IsPrime) :
    p ∈ Bad k ↔ RingHom.ker (reflection k).axis ≤ p :=
  (bad_iff hp).trans ((reflection k).in_locus _ hp)

theorem bad_dimension (k : Type u) [Field k] [NeZero (2:k)] :
    DimensionAtMostOne (Bad k) := by
  intro P Q N p q z hp hq hn
  exact (reflection k).line_dimension P Q N p q z ((bad_iff p).mp hp)
    ((bad_iff q).mp hq) ((bad_iff z).mp hn)

theorem bad_lower (k : Type u) [Field k] [NeZero (2:k)] :
    RingHom.ker (reflection k).axis ∈ Bad k ∧ maximalIdeal (Fixed k) ∈ Bad k ∧
    RingHom.ker (reflection k).axis < maximalIdeal (Fixed k) :=
  ⟨(on_axis (RingHom.ker_isPrime _)).mpr le_rfl,
    (on_axis (p:=maximalIdeal (Fixed k)) inferInstance).mpr (strict_point k).le, strict_point k⟩

#print axioms toNode_kernel
#print axioms bad_dimension
#print axioms bad_lower
end HigherReconstruction.ResidueDual.Node.Sing
