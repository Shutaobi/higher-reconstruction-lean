import HigherReconstruction.PaperJoins.Sec078ActualNamedOriginalContraction
import HigherReconstruction.PaperJoins.Sec078OriginalTwoContractionsBasesAfterDocumentedSingleton

/-! Construct the same actual marked quotient on each original geometric side,
then the original full zigzag from the literal φ. There is no formality input
in this step, so the later canonical four reconstruction is a separate consumer. -/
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

/-! Use precisely the canonical Algebra-induced Module.Finite binder
of the already checked generic finite_change/fixed-φ theorem.
Abstracting over A before applying it to the opaque geometric carrier
avoids a fresh type-class search for the Module structure on the quotient,
where the two Field/Ring projection paths could otherwise differ.
This is definitionally the original Module.Finite proposition. -/
def originalGeometricFinite78 (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  Module.Finite k A

/-! This is the actual published isolated_generator test on the very
same Input of each side.  The old abbreviation in the locus module
is private, so this local proof invokes its public supplier directly. -/
private theorem sameOriginalGeometricInputFiniteTest78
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

section Output
variable [Module.Finite R ((sections78 α).obj S)] [Module.Finite U ((sections78 β).obj S')]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
/-- The literal marks and the same full comparison. No caller chooses a second
comparison if the ordinary quotient happens to be finite. -/
structure ActualOriginalMarkedZigzag78 (φcon : G.ActualContraction ≃ₐ[k] H.ActualContraction) where
  gammaR : G.ActualContraction ≃ₐ[k] Stable R ((sections78 α).obj S)
  gammaU : H.ActualContraction ≃ₐ[k] Stable U ((sections78 β).obj S')
  readR : G.OriginalRead gammaR
  readU : H.OriginalRead gammaU
  z : COS.Zigzag (full ((C R ((sections78 α).obj S)).data k))
    (full ((C U ((sections78 β).obj S')).data k))
  finiteMark : originalGeometricFinite78 k G.ActualContraction →
    ∀ x, gammaU.symm ((FiniteQuotient.Standard.actual (T:=U) (M:=(sections78 β).obj S') k).symm
      (fullH0 ((C U ((sections78 β).obj S')).data k) (z.equiv 0 x))) =
      φcon (gammaR.symm ((FiniteQuotient.Standard.actual (T:=R) (M:=(sections78 α).obj S) k).symm
        (fullH0 ((C R ((sections78 α).obj S)).data k) x)))
end Output

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem actualTwoGeometricSidesOriginalZigzag78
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
  (¬ Isolated R → Blocks.Provides ((sections78 α).obj S) XR.input.res) →
  (¬ Isolated U → Blocks.Provides ((sections78 β).obj S') XU.input.res) →
    Nonempty (ActualOriginalMarkedZigzag78 α β G H φcon) := by
  obtain ⟨γR,readR⟩ := G.actualContractionMark
  obtain ⟨γU,readU⟩ := H.actualContractionMark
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
  intro aAR aLD bAR bLD sa sb ha hb lit pR pU
  let cR := γR.trans (FiniteQuotient.Standard.actual (T:=R) (M:=(sections78 α).obj S) k)
  let cU := γU.trans (FiniteQuotient.Standard.actual (T:=U) (M:=(sections78 β).obj S') k)
  have finiteR : originalGeometricFinite78 k G.ActualContraction ↔ Isolated R :=
    (finite_change cR).trans (sameOriginalGeometricInputFiniteTest78 XR.input t)
  have finiteU : originalGeometricFinite78 k G.ActualContraction ↔ Isolated U :=
    (finite_change (φcon.trans cU)).trans (sameOriginalGeometricInputFiniteTest78 XU.input t)
  by_cases hf : originalGeometricFinite78 k G.ActualContraction
  · have ir := finiteR.mp hf
    have iu := finiteU.mp hf
    obtain ⟨z,hz⟩ := originalFiniteContractionFixedPhi54 A B γR φcon γU hf
      (aAR ir) (aLD ir) (bAR iu) (bLD iu) iw (FiniteQuotient.Recognition.rootCondition nul)
      lh bcl sa sb ha hb (by
        letI := A.active
        let W := (C R ((sections78 α).obj S)).data k
        let F := originalPeifferLHFibre51 W lh
        exact ordinaryCOSForSameModel_of_publishedUnit53
          (originalPeifferMinimal51 W F) F.minimal.unary
          (OneObjectPresentationPC.signedOrdinaryCOS35FromDocumentedUnit53
            (originalPeifferMinimal51 W F) F.minimal.unary (lit ir)))
    exact ⟨⟨γR,γU,readR,readU,z,fun _ => hz⟩⟩
  · have ir := mt finiteR.mpr hf
    have iu := mt finiteU.mpr hf
    let φ := (γR.symm.trans φcon).trans γU
    letI := residueFinite XR.input.res
    letI := residueFinite XU.input.res
    have lR := listed_change γR (brown ir)
    have lU := listed_change φ lR
    have pr := Blocks.original inferInstance XR.input.res (FiniteQuotient.Recognition.rootCondition nul) lR (pR ir)
    have pu := Blocks.original inferInstance XU.input.res (FiniteQuotient.Recognition.rootCondition nul) lU (pU iu)
    obtain ⟨_raw,over⟩ := nonisolated φ ch nul XR.input.res XU.input.res
      lR (pr.full XR.input.res) (pu.full XU.input.res)
    obtain ⟨z,_mark⟩ := over
    exact ⟨⟨γR,γU,readR,readU,z,fun h => False.elim (hf h)⟩⟩

#print axioms actualTwoGeometricSidesOriginalZigzag78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
