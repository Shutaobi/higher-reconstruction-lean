import HigherReconstruction.IWWindow
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHTransfer

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

universe u
namespace Order.Unmarked
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] {A : Order k R M}
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
    {G : A.Model} (i : A.Unmarked G) (lh : Anchor.Local.LHInput k)

/-- Replace only the original full W's minimal transfer. -/
def withOriginalLH : A.Unmarked G := by
  letI := A.active
  exact { i with transfer := MinimalIngress.originalPeifferLHTransfer51 ((C R M).data k) lh }

/-- The very same kernel marking, before passing to any cyclic line. -/
theorem withOriginalLH_coefficient (s : (balanced ((C R M).data k)).Choice) :
    (i.withOriginalLH lh).coefficient s = i.coefficient s := rfl

theorem withOriginalLH_postnikov : (i.withOriginalLH lh).postnikov = i.postnikov := rfl

#print axioms withOriginalLH_coefficient
#print axioms withOriginalLH_postnikov

variable {R' N : Type u} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
    [IsScalarTower k R' N] [IsAdicComplete (maximalIdeal R') R']
    {B : Order k R' N} [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]
    {J : B.Model} (j : B.Unmarked J)

-- No second public higher theorem. Compile the existing consumer with the
-- *new source* bar and with precisely the old geometric markings on both sides.
example (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
    (cos : letI := A.active
           let W := (C R M).data k
           let F := MinimalIngress.originalPeifferLHFibre51 W lh
           COS.HasEnvelope (MinimalIngress.originalPeifferMinimal51 W F) F.minimal.unary)
    (θ : (C R M).A k ≃ₐ[k] (C R' N).A k) :
    fullOver ((C R M).data k) ((C R' N).data k) θ ↔
      ((Standard.target k A.locus.generator A.res).chart.intrinsic
        (Standard.target k B.locus.generator B.res).chart θ).change.transportEquiv ''
        i.postnikov = j.postnikov :=
  (i.withOriginalLH lh).higher j iw roots cos θ

end Order.Unmarked
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
