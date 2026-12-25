import HigherReconstruction.PaperJoins.Sec075NamedHKVdBNativeAugmented7565
import HigherReconstruction.PaperJoins.Sec078ActualTwoGeometricSidesOriginalPhiZigzag

/-! Apply the explicitly named, pre-deletion HK/VdB relative input to the
actual two geometric sides. The former consumer already selects the
prescribed unique augmentation in the listed branch; prove its Provides
requirement for every augmentation of the actual oneBlock End, so in
particular it receives the model of that very prescribed D. No second
finite-locus comparison, replacement of the geometry, or new axiom. -/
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
open scoped Classical

section OneSide
variable {k R M I : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] [Fintype I]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {E : Equation k I R}

omit [CharZero k] in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem providesFromOriginalEvidenceAndNamedHKVdB78
    (X : Four.Evidence E M) (t : IW223.{0})
    (roots : HHPrimitive.Block.RootCondition k) :
    letI := X.input.finite
    (∀ D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (Blocks.oneBlock R M),
      NamedHKVdBNative7565 X.input.res D E) →
    Blocks.Provides M X.input.res := by
  letI := X.input.finite
  intro hk
  have nccr : NCCRData E M :=
    ⟨X.four, X.normal, X.input.finite, X.input.noFree, X.input.push.mcmEnd, (X.order t).third⟩
  intro D
  obtain ⟨model⟩ := hk D roots nccr
  exact NativeAugmentedHKVdBModel7565.markedAtOriginalD X.input.res D model

#print axioms providesFromOriginalEvidenceAndNamedHKVdB78
end OneSide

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

attribute [local irreducible] OriginalSameGeometricSide78.evidence
attribute [local irreducible] OriginalSameGeometricSide78.ActualContraction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem actualTwoGeometricSidesOriginalZigzagFromNamedHKVdB78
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
  (¬ Isolated R →
    ∀ D : EndAugmented (k:=k) (N:=fun _ : Unit => ((sections78 α).obj S))
      (Blocks.oneBlock R ((sections78 α).obj S)),
    NamedHKVdBNative7565 XR.input.res D E) →
  (¬ Isolated U →
    ∀ D : EndAugmented (k:=k) (N:=fun _ : Unit => ((sections78 β).obj S'))
      (Blocks.oneBlock U ((sections78 β).obj S')),
    NamedHKVdBNative7565 XU.input.res D E') →
    Nonempty (ActualOriginalMarkedZigzag78 α β G H φcon) := by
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
  intro aAR aLD bAR bLD sa sb ha hb lit hkR hkU
  let roots := FiniteQuotient.Recognition.rootCondition nul
  have pR (ir : ¬ Isolated R) : Blocks.Provides ((sections78 α).obj S) XR.input.res :=
    providesFromOriginalEvidenceAndNamedHKVdB78 XR t roots (hkR ir)
  have pU (iu : ¬ Isolated U) : Blocks.Provides ((sections78 β).obj S') XU.input.res :=
    providesFromOriginalEvidenceAndNamedHKVdB78 XU t roots (hkU iu)
  exact actualTwoGeometricSidesOriginalZigzag78
    (E:=E) (E':=E') (K:=K) (m:=m) α β G H φcon t ch nul brown iw lh bcl
    aAR aLD bAR bLD sa sb ha hb lit pR pU

#print axioms actualTwoGeometricSidesOriginalZigzagFromNamedHKVdB78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end