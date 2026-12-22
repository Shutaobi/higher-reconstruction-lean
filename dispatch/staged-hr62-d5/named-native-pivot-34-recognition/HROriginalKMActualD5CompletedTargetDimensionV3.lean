import HROriginalKMActualCompletedTargetNormal
import HROriginalKMRegularRingSemantics

/-! Exact dimension of the original completed contraction target, not
the relative fibre dimension of its resolution. Stacks 032C supplies the
dimension of the same formal four-variable disk; 00KW supplies the drop
by one for the actual nonzerodivisor nonunit equation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular
open HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def D5FormalDiskDimension_032C : Prop :=
  ∀ (K : Type u) [Field K], KrullDimensionExactly (S K) 4

def NonzeroPrincipalDimensionDrop_00KW : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (x : R) (n : ℕ),
    IsNoetherianRing R → Function.Injective (fun y : R => x * y) →
      ¬ IsUnit x → KrullDimensionExactly R (n + 1) →
      KrullDimensionExactly (R ⧸ Ideal.span {x}) n

theorem actualD5CompletedTarget_dimension_three
    (K : Type u) [Field K] [CharZero K] (c : K)
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (tag032C : D5FormalDiskDimension_032C.{u})
    (tag00KW : NonzeroPrincipalDimensionDrop_00KW.{u}) :
    KrullDimensionExactly (Local.BaseRing c) 3 := by
  have hNZ : Function.Injective (fun a : S K => H_c c * a) := by
    intro a b hab
    apply sub_eq_zero.mp
    change H_c c * a = H_c c * b at hab
    have h : H_c c * (a - b) = 0 := (mul_sub (H_c c) a b).trans (sub_eq_zero.mpr hab)
    exact (mul_eq_zero.mp h).resolve_left (Local.H_nonzero c)
  exact tag00KW (S K) (H_c c) 3 (originalFormalAmbient_noetherian_of_tag0316 K tag0316)
    hNZ (Local.H_nonunit c) (tag032C K)

#print axioms actualD5CompletedTarget_dimension_three
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
