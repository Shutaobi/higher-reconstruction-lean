import HigherReconstruction.PaperJoins.Sec053FixedPhiOriginalTernaries
import HigherReconstruction.PeifferFiniteOmega

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian

variable {k : Type} [Field k]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 700000 in
/-- Ordinary normalized cochains, with coefficients in the actual zero module.
The quotient is by its own ordinary boundaries, not by the order's projective bound. -/
theorem ordinaryHHZeroOfOmega54
    {D C : Type} [Ring D] [Ring C] [Algebra k D] [Algebra k C]
    [Algebra (O k) C] [IsScalarTower k (O k) C]
    (P : Parameter k D C) (zero : Subsingleton (Omega k C)) :
    Subsingleton (FixedPhi.Ordinary.HH P.actions (3 : ℤ)) := by
  constructor
  intro x y
  obtain ⟨s,rfl⟩ := Submodule.mkQ_surjective
    (FixedPhi.Ordinary.bounds P.actions (3 : ℤ)) x
  obtain ⟨t,rfl⟩ := Submodule.mkQ_surjective
    (FixedPhi.Ordinary.bounds P.actions (3 : ℤ)) y
  exact congrArg (FixedPhi.Ordinary.classOf P.actions (3 : ℤ))
    (show s = t from Subtype.ext (funext (fun w => zero.elim (s.val w) (t.val w))))

#print axioms ordinaryHHZeroOfOmega54

open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone
attribute [local instance] Standard.stable_finite
open FixedPhi.Ordinary

variable {R M : Type} [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
/-- The line of this chosen minimal model is the zero singleton even if the
original contraction algebra is nonzero and finite. -/
theorem originalTernaryLineFinite54 [Module.Finite k (Stable R M)]
    (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k))) :
    originalOrdinaryCentralK53 A ar ld F = {0} := by
  letI : Subsingleton (HH A.pack.chart.actions 3) := ordinaryHHZeroOfOmega54 A.pack.chart A.pack.chart.omega_zero
  have h : (originalOrdinaryCentralK53 A ar ld F).Nonempty := by
    letI := A.active
    unfold originalOrdinaryCentralK53
    exact ⟨_, _, ⟨(1 : Subring.center _), rfl⟩, rfl⟩
  obtain ⟨z,hz⟩ := h
  ext y
  constructor
  · intro _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  · intro _
    exact (Subsingleton.elim z y) ▸ hz

#print axioms originalTernaryLineFinite54
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
