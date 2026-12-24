import HigherReconstruction.NQBooth
import HigherReconstruction.IJActive
import HigherReconstruction.PeifferThrough

/-! The original single-category endpoint, not another two-ring wrapper.
Use actual nonzero H0 of the original NCCR quotient to prove its summand
is nonfree. The already proved single-site finite localization restriction
can then be instantiated at the same BoothSite with no chosen supported
generator, no extra nonfreeness assumption, and no second tilting model. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M]
    (A : Order k R M)

include A

/-- The actual stable quotient cannot have vanished: A.active was proved
from the original singular support. A free original M would factor its own
identity through itself, contradicting that actual nonzero quotient. -/
theorem originalNCCRSummandNotFree53 : ¬ Module.Free R M := by
  intro h
  letI := h
  letI := A.active
  have z := (stable_zero (T:=R) (M:=M) (1 : Module.End R M)).mpr
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearMap.id, LinearMap.id, fun _ => rfl⟩
  have hz : (1 : Stable R M) = 0 := z
  have q := congrArg (actual (T:=R) (M:=M) k) hz
  rw [map_one, map_zero] at q
  exact one_ne_zero q

variable [CharZero k] {I : Type} [Fintype I] [DecidableEq I]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}

/-- The original actual localized perfect category's intrinsic finite
restriction is the category supported at the original residue. The
nonpositive comparison is the cited Booth646 at this precise site;
Takahashi is used on the actual MCM representatives, not a new marking.
The lower proof restrict_column uses finite End, not the false assertion
that the nonisolated original M is itself supported at the closed point. -/
theorem originalSupportedDsgOfSameBoothSite53 (sa : BoothSite E M K m)
    (ha : sa.arrow.Comparison sa.src)
    (oa : Models.Classification E sa.sg sa.Γ) :
    Nonempty (Cat.Path (K.model (full ((C R M).data k))).Z.finite
      (Cat.closedWorld sa.sg (sa.Γ (R ⧸ maximalIdeal R)))) := by
  let O := sa.realize ha (Models.order_of_cm E sa.sg sa.Γ A.base_depth oa)
  exact O.derived_cut (originalNCCRSummandNotFree53 A)

#print axioms originalNCCRSummandNotFree53
#print axioms originalSupportedDsgOfSameBoothSite53
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
