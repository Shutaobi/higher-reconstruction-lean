import HigherReconstruction.IWWindow
import HigherReconstruction.PaperJoins.Sec053SignedWindowCriterion
import HigherReconstruction.D5GeoOrbitClass

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
open PeifferLinear PeifferBridge TwoTerm

attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

universe u
namespace Order.Unmarked
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] {A : Order k R M}
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
    {G : A.Model} (i : A.Unmarked G)
variable {R' N : Type u} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
    [IsScalarTower k R' N] [IsAdicComplete (maximalIdeal R') R']
    {B : Order k R' N} [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]
    {J : B.Model} (j : B.Unmarked J)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2600000 in
/-- The actual original dualities in the two temporary charts; θ is prescribed. -/
theorem fullOver_iff_canonicalPeiffer_m3
    (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
    (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
    (θ : (C R M).A k ≃ₐ[k] (C R' N).A k) :
    letI := A.active
    letI := B.active
    let s : (balanced ((C R M).data k)).Choice := Classical.choice (balanced ((C R M).data k)).choices_exist
    let r : (balanced ((C R' N).data k)).Choice := Classical.choice (balanced ((C R' N).data k)).choices_exist
    let P : Parameter k ((C R M).A k) i.temporary.R := i.temporary.chart
    let Q : Parameter k ((C R' N).A k) j.temporary.R := j.temporary.chart
    fullOver ((C R M).data k) ((C R' N).data k) θ ↔
      SignedCriterionPC.sameSignedLine (k:=k) (D:=i.temporary.R) (E:=j.temporary.R)
        ((C R M).data k) ((C R' N).data k) P Q θ s r
        (i.coefficient s).coefficients (j.coefficient r).coefficients s r := by
  letI := A.active
  letI := B.active
  let s : (balanced ((C R M).data k)).Choice := Classical.choice (balanced ((C R M).data k)).choices_exist
  let r : (balanced ((C R' N).data k)).Choice := Classical.choice (balanced ((C R' N).data k)).choices_exist
  let P : Parameter k ((C R M).A k) i.temporary.R := i.temporary.chart
  let Q : Parameter k ((C R' N).A k) j.temporary.R := j.temporary.chart
  exact (i.window j iw roots cos θ).trans
    (SignedCriterionPC.window_iff_sameSignedLine (k:=k) (D:=i.temporary.R) (E:=j.temporary.R)
      ((C R M).data k) ((C R' N).data k) P Q θ s r
      (i.coefficient s).coefficients (j.coefficient r).coefficients s r)

#print axioms fullOver_iff_canonicalPeiffer_m3
end Order.Unmarked
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
