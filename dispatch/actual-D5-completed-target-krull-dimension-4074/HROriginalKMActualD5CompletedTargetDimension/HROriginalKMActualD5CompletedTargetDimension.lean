import HROriginalKMActualCompletedTargetNormal
import HROriginalKMRegularRingSemantics

/-! Exact dimension of the original completed contraction target, not
the relative fibre dimension of its resolution. Stacks 032C supplies the
dimension of the same formal four-variable disk; 00KW supplies the drop
by one for the actual nonzero nonunit equation in its local domain. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular
open HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def D5FormalDiskDimension_032C : Prop :=
  ∀ (K : Type u) [Field K], KrullDimensionExactly (S K) 4

def NonzeroPrincipalDimensionDrop_00KW : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R] (x : R) (n : ℕ),
    IsNoetherianRing R → x ≠ 0 → ¬ IsUnit x → KrullDimensionExactly R (n + 1) →
      KrullDimensionExactly (R ⧸ Ideal.span {x}) n

theorem actualD5CompletedTarget_dimension_three
    (K : Type u) [Field K] [CharZero K] (c : K)
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (tag032C : D5FormalDiskDimension_032C.{u})
    (tag00KW : NonzeroPrincipalDimensionDrop_00KW.{u}) :
    KrullDimensionExactly (Local.BaseRing c) 3 :=
  tag00KW (S K) (H_c c) 3 (originalFormalAmbient_noetherian_of_tag0316 K tag0316)
    (Local.H_nonzero c) (Local.H_nonunit c) (tag032C K)

#print axioms actualD5CompletedTarget_dimension_three
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
