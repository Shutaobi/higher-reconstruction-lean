import HigherReconstruction.PaperJoins.Sec053FixedPhiOnActualFreeColumnBoothSites
import HigherReconstruction.PaperJoins.Sec053OriginalCompletedQuotientToSameDsgSingleSide

/-! The same free-column Booth site used to test the fixed H⁰-mark has a full
singularity target. This uses the given NCCR's third projectivity to generate
by Γ(M); it does not identify Γ(M) with the residue object. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry ResidueDual.Node.Chart OneCurve.Four

variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    {K : Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R}

/-- Compute the actual Γ(M) comparison from the rank-one free column, before
any use of a support-order classification or of a normalized residue. -/
def originalFreeColumnBoothComponent53 (sa : BoothSite E M K m)
    (h : sa.arrow.Comparison sa.src) : FreeComponent.AtColumn K R M where
  perf := sa.perf
  sg := sa.sg
  Γ := sa.Γ
  image := sa.image
  reps := sa.original.representatives
  free := sa.original.free sa.image
  shifts := sa.original.shifts
  cones := sa.original.cones sa.normalization.cones
  model := sa.model
  f := sa.f
  F := sa.F
  Q := sa.Q
  gen := sa.gen
  arrow := sa.arrow
  src := sa.src
  comparison := h
  column := sa.column
  universal := ⟨sa.shifts, sa.original.complete, sa.fill, sa.descent, sa.ext⟩
  keller := sa.keller

set_option maxRecDepth 12000 in
set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 1600000 in
/-- No auxiliary Geometric input, second comparison to End(ΓM), generator
assumption, or support classification. The period lives on End(fQ). -/
theorem originalFreeColumnBoothSiteGivesWholeDsg53
    (A : Order k R M) (sa : BoothSite E M K m)
    (h : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i)) :
    Nonempty (Cat.Path (K.model (full ((C R M).data k))).Z sa.sg) := by
  let r := originalFreeColumnBoothComponent53 sa h
  have g : sa.sg.G.Generator (sa.Γ M) :=
    sa.image.singular sa.original.shifts (sa.original.cones sa.normalization.cones)
      sa.original.representatives (sa.original.free sa.image) M
      A.bounds
  obtain ⟨p, hp⟩ := K.identify r.keller r.gen r.comparisonAt.source
  obtain ⟨q⟩ := p.localize r.model (K.model (full ((C R M).data k))) hp
  obtain ⟨v⟩ := r.universal.recover (r.comparisonAt.action (sa.original.at_period sa.image (sa.f sa.Q)))
  exact ⟨q.symm.comp (v.path.comp (sa.sg.B.exhaust (g.replace r.reduced)))⟩

#print axioms originalFreeColumnBoothComponent53
#print axioms originalFreeColumnBoothSiteGivesWholeDsg53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end