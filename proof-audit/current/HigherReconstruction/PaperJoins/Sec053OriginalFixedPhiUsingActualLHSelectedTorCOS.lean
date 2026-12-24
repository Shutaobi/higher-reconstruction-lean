import HigherReconstruction.PaperJoins.Sec053OriginalTwoNCCRsFixedPhiAndThreeDataFromActualTor
import HigherReconstruction.PaperJoins.Sec053FixedPhiFromLocalLHAndDerivedBCL
import HigherReconstruction.PaperJoins.Sec053PublishedCOS35UnitSuppliesBasedSameModel

/-! Original LH-selected sufficient and necessary criterion with literal
given original stable isomorphism. Separated from the independent native
necessity observer; the exact declaration below printed only standard axioms
in 1249, although that whole combined module timed out in the observer. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone HHBarMap HHBarMap.DGSide Periodic
open MinimalIngress HigherReconstruction.OriginalFiniteTorPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]
    (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type u} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
    [IsScalarTower k R' N] [IsAdicComplete (maximalIdeal R') R']
    (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The original fixed-phi iff with no caller-chosen local fibre, Peiffer
sections, BCL restriction or based COS comparison. LH and BCL act on the
actual two original adjoined algebras; Booth Tor is asked explicitly on
the selected LH transfer before any singularity comparison. Both K's
are formed from the selected models' OWN actual m3 classes. -/
theorem originalFixedPhiOnLHSelectedOwnM3FromPublishedInputsTor53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torA : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torB : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (cos : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      originalCOS35At43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) ↔
    letI := A.active
    letI := B.active
    let F := originalPeifferLHFibre51 ((C R M).data k) lh
    let G := originalPeifferLHFibre51 ((C R' N).data k) lh
    A.pack.chart.phiStar B.pack.chart φ 3 '' originalOrdinaryCentralK53 A aAR aLD F =
      originalOrdinaryCentralK53 B bAR bLD G := by
  letI := A.active
  letI := B.active
  let W := (C R M).data k
  let V := (C R' N).data k
  let F := originalPeifferLHFibre51 W lh
  let G := originalPeifferLHFibre51 V lh
  let s := originalLHPeifferChoice53 W F
  let t := originalLHPeifferChoice53 V G
  obtain ⟨f⟩ := NCCR.BCL.native_on_adjoin W bcl
  obtain ⟨g⟩ := NCCR.BCL.native_on_adjoin V bcl
  have cos' : ordinaryCOSForSameModel43 (originalPeifferMinimal51 W F) F.minimal.unary :=
    ordinaryCOSForSameModel_of_publishedUnit53 (originalPeifferMinimal51 W F) F.minimal.unary cos
  have h := originalFixedPhiOnTwoGivenNCCRsFromTor53 A B φ aAR aLD bAR bLD
    s s t t iwA iwB roots F G
    (NCCR.BCL.linear_restriction W f) (NCCR.BCL.linear_restriction V g) torA torB cos'
  change _ ↔ A.pack.chart.phiStar B.pack.chart φ 3 '' originalOrdinaryCentralK53 A aAR aLD F =
    originalOrdinaryCentralK53 B bAR bLD G
  rw [originalOrdinaryCentralK53_read A aAR aLD F s s,
    originalOrdinaryCentralK53_read B bAR bLD G t t]
  exact h

#print axioms originalFixedPhiOnLHSelectedOwnM3FromPublishedInputsTor53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
