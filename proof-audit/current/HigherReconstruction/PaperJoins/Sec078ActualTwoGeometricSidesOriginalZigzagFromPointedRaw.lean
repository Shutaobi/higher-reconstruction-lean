import HigherReconstruction.PaperJoins.Sec078ActualTwoGeometricSidesOriginalPhiZigzag
import HigherReconstruction.PaperJoins.Sec078OriginalPointedRawVdBSuppliesProvides

/-! Direct replacement of the two nonfinite Provides ports by the literal
actual original pointed raw maps. Keep the already checked branch theorem. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open AlgebraicGeometry CategoryTheory
open D5ActualAffine D5ActualAffine.OriginalCurveMark D5Contact.Formal.Geometry.Cech
open scoped ModuleCat.Algebra
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Series
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open ResidueDual.Node.Chart HHPrimitive.COS.OriginalZeroIngress
open HHBarMap HHBarMap.DGSide MinimalIngress Order.NoRollPC
variable {k : Type} [Field k] [CharZero k] {R U : CommRingCat.{0}}
  [Algebra k R] [Algebra k U] [IsDomain R] [IsDomain U]
  [IsLocalRing R] [IsLocalRing U] [IsNoetherianRing R] [IsNoetherianRing U]
  [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
  {X X' : Scheme.{0}} [CompactSpace X] [CompactSpace X'] (α : X ⟶ AlgebraicGeometry.Spec R) (β : X' ⟶ AlgebraicGeometry.Spec U)
  {T S : X.Modules} {T' S' : X'.Modules}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {E : Equation k I R} {E' : Equation k J U}
  {K : Periodic.Cat.Perfect.{0,1} k} {m : Morse k}

variable (G : OriginalSameGeometricSide78 E α T S)
  (H : OriginalSameGeometricSide78 E' β T' S')

/-! Keep the actual side evidence opaque to elaboration here. Its definitional
formula has already been proved at each original f, and every consumer below
uses exactly this same expression, so no unfolding of the enormous affine
cover construction is required. -/
attribute [local irreducible] OriginalSameGeometricSide78.evidence
attribute [local irreducible] OriginalSameGeometricSide78.ActualContraction

/-! This is the actual published isolated_generator test on the very
same Input of each side.  The old abbreviation in the locus module
is private, so this local proof invokes its public supplier directly. -/
private theorem sameOriginalRawInputFiniteTest78
    {k R M : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (D : Input k R M) (iw : IW223.{0}) :
    Module.Finite k ((C R M).A k) ↔ Isolated R := by
  letI : CommRing D.S := D.ring
  letI : IsLocalRing D.S := D.localRing
  letI : IsNoetherianRing D.S := D.noetherian
  letI : IsDomain D.S := D.domain
  letI : Algebra k D.S := D.coeff
  letI : Algebra D.S R := D.quotient
  letI : IsScalarTower k D.S R := D.base
  letI : Module D.S M := D.action
  letI : IsScalarTower D.S R M := D.tower
  letI : IsScalarTower k D.S M := D.scalar
  letI : Module.Finite R M := D.finite
  exact HigherReconstruction.FiniteQuotient.Recognition.Periodic.isolated_generator D.eqn D.sys D.push.mcm k (D.order iw).bounds D.res

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem actualTwoGeometricSidesOriginalZigzagFromPointedRaw78
    (φcon : G.ActualContraction ≃ₐ[k] H.ActualContraction)
    (t : IW223.{0}) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k G.ActualContraction)
    (iw : NCCR.IW.Criterion k) (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k) :
  let XR := G.evidence
  let XU := H.evidence
  letI : Module.Finite R ((sections78 α).obj S) := XR.input.finite
  letI : Module.Finite U ((sections78 β).obj S') := XU.input.finite
  letI : IsEmpty (Corner R ((sections78 α).obj S)) := XR.input.noFree
  letI : IsEmpty (Corner U ((sections78 β).obj S')) := XU.input.noFree
  let A := XR.order t
  let B := XU.order t
  letI : Algebra k A.S := XR.input.coeff
  letI : IsScalarTower k A.S R := XR.input.base
  letI : Module A.S ((sections78 α).obj S) := XR.input.action
  letI : IsScalarTower A.S R ((sections78 α).obj S) := XR.input.tower
  letI : IsScalarTower k A.S ((sections78 α).obj S) := XR.input.scalar
  letI : Algebra k B.S := XU.input.coeff
  letI : IsScalarTower k B.S U := XU.input.base
  letI : Module B.S ((sections78 β).obj S') := XU.input.action
  letI : IsScalarTower B.S U ((sections78 β).obj S') := XU.input.tower
  letI : IsScalarTower k B.S ((sections78 β).obj S') := XU.input.scalar
  (Isolated R → A.ARAt A.model) → (Isolated R → A.stacksAt) →
  (Isolated U → B.ARAt B.model) → (Isolated U → B.stacksAt) →
  ∀ (sa : BoothSite E ((sections78 α).obj S) K m) (sb : BoothSite E' ((sections78 β).obj S') K m),
  (∀ n : ℤ, n ≤ 0 → Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH n)) →
  (∀ n : ℤ, n ≤ 0 → Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH n)) →
  (Isolated R →
    letI := A.active
    let W := (C R ((sections78 α).obj S)).data k
    let F := originalPeifferLHFibre51 W lh
    OneObjectSourceSlot.LiteratureAtThePoint53
      (originalPeifferMinimal51 W F) F.minimal.unary) →
  (¬ Isolated R → Blocks.OriginalPointedRawVdB78 (k:=k) (R:=R) ((sections78 α).obj S) XR.input.res) →
  (¬ Isolated U → Blocks.OriginalPointedRawVdB78 (k:=k) (R:=U) ((sections78 β).obj S') XU.input.res) →
    Nonempty (ActualOriginalMarkedZigzag78 α β G H φcon) := by
  obtain ⟨γR,_readR⟩ := G.actualContractionMark
  obtain ⟨γU,_readU⟩ := H.actualContractionMark
  let XR := G.evidence
  let XU := H.evidence
  letI : Module.Finite R ((sections78 α).obj S) := XR.input.finite
  letI : Module.Finite U ((sections78 β).obj S') := XU.input.finite
  letI : IsEmpty (Corner R ((sections78 α).obj S)) := XR.input.noFree
  letI : IsEmpty (Corner U ((sections78 β).obj S')) := XU.input.noFree
  let A := XR.order t
  let B := XU.order t
  letI : Algebra k A.S := XR.input.coeff
  letI : IsScalarTower k A.S R := XR.input.base
  letI : Module A.S ((sections78 α).obj S) := XR.input.action
  letI : IsScalarTower A.S R ((sections78 α).obj S) := XR.input.tower
  letI : IsScalarTower k A.S ((sections78 α).obj S) := XR.input.scalar
  letI : Algebra k B.S := XU.input.coeff
  letI : IsScalarTower k B.S U := XU.input.base
  letI : Module B.S ((sections78 β).obj S') := XU.input.action
  letI : IsScalarTower B.S U ((sections78 β).obj S') := XU.input.tower
  letI : IsScalarTower k B.S ((sections78 β).obj S') := XU.input.scalar
  dsimp only
  intro aAR aLD bAR bLD sa sb ha hb lit rawR rawU
  let cR := γR.trans (FiniteQuotient.Standard.actual (T:=R) (M:=(sections78 α).obj S) k)
  let cU := γU.trans (FiniteQuotient.Standard.actual (T:=U) (M:=(sections78 β).obj S') k)
  have finiteR : originalGeometricFinite78 k G.ActualContraction ↔ Isolated R :=
    (finite_change cR).trans (sameOriginalRawInputFiniteTest78 XR.input t)
  have finiteU : originalGeometricFinite78 k G.ActualContraction ↔ Isolated U :=
    (finite_change (φcon.trans cU)).trans (sameOriginalRawInputFiniteTest78 XU.input t)
  let roots := FiniteQuotient.Recognition.rootCondition nul
  have pR (ir : ¬ Isolated R) : Blocks.Provides ((sections78 α).obj S) XR.input.res :=
    (rawR ir).provides XR.input.noFree roots (listed_change γR (brown ir))
  have pU (iu : ¬ Isolated U) : Blocks.Provides ((sections78 β).obj S') XU.input.res := by
    have ir : ¬ Isolated R := fun h => iu (finiteU.mp (finiteR.mpr h))
    let φ := (γR.symm.trans φcon).trans γU
    have lR := listed_change γR (brown ir)
    have lU := listed_change φ lR
    exact (rawU iu).provides XU.input.noFree roots lU
  exact actualTwoGeometricSidesOriginalZigzag78
    (E:=E) (E':=E') (K:=K) (m:=m) α β G H φcon t ch nul brown iw lh bcl
    aAR aLD bAR bLD sa sb ha hb lit pR pU

#print axioms actualTwoGeometricSidesOriginalZigzagFromPointedRaw78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
