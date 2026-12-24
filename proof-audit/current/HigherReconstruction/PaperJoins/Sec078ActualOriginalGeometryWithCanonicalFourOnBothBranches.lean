import HigherReconstruction.PaperJoins.Sec078OriginalTwoContractionsBasesAfterDocumentedSingleton
import HigherReconstruction.PaperJoins.Sec078OriginalTwoBoothModelsToTrueSYCanonicalFour
import HigherReconstruction.PaperJoins.Sec078TrueSameOriginalMorphismFiniteCoverEvidence
import HigherReconstruction.PaperJoins.Sec078OriginalBasicProjectorsToActualSectionsPushFields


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
  [IsIso (nativeActualRelativeStructureUnit α).toDirectImageHom]
  [IsIso (nativeActualRelativeStructureUnit β).toDirectImageHom]
  {T S : X.Modules} {T' S' : X'.Modules}
  [Algebra k (CategoryTheory.End T)] [Algebra k (CategoryTheory.End T')]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {E : Equation k I R} {E' : Equation k J U}
  {K : Periodic.Cat.Perfect.{0,1} k} {m : Morse k}


open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic
open DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open Motion Motion.Stokes Motion.Stokes.Configuration
variable {kw : Type} [Field kw] [CharZero kw]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Corollary 7.8 via the canonical printed four conditions of Theorem 2.1,
on the same original finite Cech covers and VdB pushforward data.
The only input between the two schemes is their ordinary contraction-algebra
isomorphism. No selected isomorphism of residue objects or rings, no separate
stable-algebra comparison, and no dg route is an input. No separately supplied
old Models.Classification, chart.Presentation or across-size Keller glue. -/
theorem originalTwoContractionsViaTheirActualCoversAndCanonicalFour78
  (i₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
  (i₁ : S ⟶ T) (p₁ : T ⟶ S)
  (aa : i₀ ≫ p₀ = 𝟙 _) (ba : i₁ ≫ p₀ = 0)
  (ab : i₀ ≫ p₁ = 0) (bb : i₁ ≫ p₁ = 𝟙 _) (tot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 T)
  (i₀' : nativeStructureModule X' ⟶ T') (p₀' : T' ⟶ nativeStructureModule X')
  (i₁' : S' ⟶ T') (p₁' : T' ⟶ S')
  (aa' : i₀' ≫ p₀' = 𝟙 _) (ba' : i₁' ≫ p₀' = 0)
  (ab' : i₀' ≫ p₁' = 0) (bb' : i₁' ≫ p₁' = 𝟙 _) (tot' : p₀' ≫ i₀' + p₁' ≫ i₁' = 𝟙 T')
  (V : CategoryTheory.End T ≃ₐ[k] Module.End R ((sections78 α).obj T))
  (vnat : ∀ z : CategoryTheory.End T, V z = ((sections78 α).map z.asHom).hom)
  (V' : CategoryTheory.End T' ≃ₐ[k] Module.End U ((sections78 β).obj T'))
  (vnat' : ∀ z : CategoryTheory.End T', V' z = ((sections78 β).map z.asHom).hom)
  [_jr : (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀))).IsTwoSided] [_ju : (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀'))).IsTwoSided]
  (φcon :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    letI : Semiring (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))).toSemiring
    (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ≃ₐ[k] (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))))
  (fourR : Fintype.card I = 4) (normalR : Height.Normal R)
  (epsilonR : AlgebraicGeometry.Spec (NativeSameFFractionRing R) ⟶ X)
  (genericSquareR : epsilonR ≫ α = AlgebraicGeometry.Spec.map (nativeSameFFractionMap R))
  (finiteOR : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
      nativeSameFGlobalStructureAlgebra α
    Module.Finite R (NativeSameFGlobalSectionRing X))
  (genericInjR : Function.Injective epsilonR.appTop.hom)
  {omegaBR : (AlgebraicGeometry.Spec R).Modules} {pullR omegaXR : X.Modules}
  (eBR : nativeStructureModule (AlgebraicGeometry.Spec R) ≅ omegaBR)
  (etaR : NativeActualRelativeSectionUnit α omegaBR pullR)
  (hEtaR : etaR.IsCanonicalPullbackUnit) (nuR : pullR ≅ omegaXR)
  (vanR : letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) omegaXR s) :=
        nativeSameFSectionSlotModule α (nativeSameFFiniteAffineOpen X) omegaXR
      let D := nativeSameFCechSectionRestrictions α (nativeSameFFiniteAffineOpen X) omegaXR
      ∀ n, Subsingleton (Coh (delta D.asStrict.edges n) (delta D.asStrict.edges (n+1))))
  (activeR : CategoryTheory.End.of (p₁ ≫ i₁) ≠ 0)
  (primitiveR : ∀ v : CategoryTheory.End T, v*v=v →
    CategoryTheory.End.of (p₁ ≫ i₁) * v = v →
    v * CategoryTheory.End.of (p₁ ≫ i₁) = v →
    v = 0 ∨ v = CategoryTheory.End.of (p₁ ≫ i₁))
  (distinctR : ¬ ∃ x y : CategoryTheory.End T,
    y*x = CategoryTheory.End.of (p₀ ≫ i₀) ∧ x*y = CategoryTheory.End.of (p₁ ≫ i₁))
  (finiteNR : Module.Finite R ((sections78 α).obj S))
  (mcmEndR : Depth.AtLeast R (Module.End R (R × (sections78 α).obj S)) 3)
  (rightGlobalR : FiniteRight (Module.End R (R × (sections78 α).obj S)))
  (fourU : Fintype.card J = 4) (normalU : Height.Normal U)
  (epsilonU : AlgebraicGeometry.Spec (NativeSameFFractionRing U) ⟶ X')
  (genericSquareU : epsilonU ≫ β = AlgebraicGeometry.Spec.map (nativeSameFFractionMap U))
  (finiteOU : letI : Algebra U (NativeSameFGlobalSectionRing X') :=
      nativeSameFGlobalStructureAlgebra β
    Module.Finite U (NativeSameFGlobalSectionRing X'))
  (genericInjU : Function.Injective epsilonU.appTop.hom)
  {omegaBU : (AlgebraicGeometry.Spec U).Modules} {pullU omegaXU : X'.Modules}
  (eBU : nativeStructureModule (AlgebraicGeometry.Spec U) ≅ omegaBU)
  (etaU : NativeActualRelativeSectionUnit β omegaBU pullU)
  (hEtaU : etaU.IsCanonicalPullbackUnit) (nuU : pullU ≅ omegaXU)
  (vanU : letI : ∀ s, Module U (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X') omegaXU s) :=
        nativeSameFSectionSlotModule β (nativeSameFFiniteAffineOpen X') omegaXU
      let D := nativeSameFCechSectionRestrictions β (nativeSameFFiniteAffineOpen X') omegaXU
      ∀ n, Subsingleton (Coh (delta D.asStrict.edges n) (delta D.asStrict.edges (n+1))))
  (activeU : CategoryTheory.End.of (p₁' ≫ i₁') ≠ 0)
  (primitiveU : ∀ v : CategoryTheory.End T', v*v=v →
    CategoryTheory.End.of (p₁' ≫ i₁') * v = v →
    v * CategoryTheory.End.of (p₁' ≫ i₁') = v →
    v = 0 ∨ v = CategoryTheory.End.of (p₁' ≫ i₁'))
  (distinctU : ¬ ∃ x y : CategoryTheory.End T',
    y*x = CategoryTheory.End.of (p₀' ≫ i₀') ∧ x*y = CategoryTheory.End.of (p₁' ≫ i₁'))
  (finiteNU : Module.Finite U ((sections78 β).obj S'))
  (mcmEndU : Depth.AtLeast U (Module.End U (U × (sections78 β).obj S')) 3)
  (rightGlobalU : FiniteRight (Module.End U (U × (sections78 β).obj S')))
  (t : IW223.{0})
  (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
  (brown :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    ¬ Isolated R → Single.Listed k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))))
  (iw : NCCR.IW.Criterion k) (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
  (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
  (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k U)
  (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
  (hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
  (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
    Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
    Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
  (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
  (scalar : ℝ →+* kw)
  (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
    (E.orderA5 m))
  (D : ResidueDual.Node.Chart.Core (k':=kw) k)
  (cos : Graph.COS41.{0,0} kw)
  (dr : (E.split m).o.isSome = true → DRComponentInput kw (E.split m).residual)
  (dr' : DR22 ((E.split m).normalized.ordered kw) (fixedLabels (E.split m).residual)
    (width (E.split m).residual))
  (period : Hyperbolic.Periodicity k)
  (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
  (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=U) (Fintype.card J - 1)) :
  let basicR := originalBasicSectionsFields78 (k:=k) α i₀ p₀ i₁ p₁ aa ba ab bb tot V vnat activeR primitiveR distinctR
  let basicU := originalBasicSectionsFields78 (k:=k) β i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V' vnat' activeU primitiveU distinctU
  let pushR : Push R ((sections78 α).obj S) :=
    ⟨finiteNR, basicR.1, basicR.2, mcmEndR, rightGlobalR⟩
  let pushU : Push U ((sections78 β).obj S') :=
    ⟨finiteNU, basicU.1, basicU.2, mcmEndU, rightGlobalU⟩
  let XR := originalFiniteCoverEvidence78 α (N:=S) E fourR normalR epsilonR genericSquareR
    finiteOR genericInjR eBR etaR hEtaR nuR vanR pushR
  let XU := originalFiniteCoverEvidence78 β (N:=S') E' fourU normalU epsilonU genericSquareU
    finiteOU genericInjU eBU etaU hEtaU nuU vanU pushU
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
    Nonempty (R ≃ₐ[k] U) := by
  let basicR := originalBasicSectionsFields78 (k:=k) α i₀ p₀ i₁ p₁ aa ba ab bb tot V vnat activeR primitiveR distinctR
  let basicU := originalBasicSectionsFields78 (k:=k) β i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V' vnat' activeU primitiveU distinctU
  let pushR : Push R ((sections78 α).obj S) :=
    ⟨finiteNR, basicR.1, basicR.2, mcmEndR, rightGlobalR⟩
  let pushU : Push U ((sections78 β).obj S') :=
    ⟨finiteNU, basicU.1, basicU.2, mcmEndU, rightGlobalU⟩
  let XR := originalFiniteCoverEvidence78 α (N:=S) E fourR normalR epsilonR genericSquareR
    finiteOR genericInjR eBR etaR hEtaR nuR vanR pushR
  let XU := originalFiniteCoverEvidence78 β (N:=S') E' fourU normalU epsilonU genericSquareU
    finiteOU genericInjU eBU etaU hEtaU nuU vanU pushU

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
  obtain ⟨z⟩ := originalTwoContractionsFullZigzagFromGivenPhi78
    (E:=E) (E':=E') (K:=K) (m:=m) α β
    i₀ p₀ i₁ p₁ aa ba ab bb tot i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot'
    V vnat V' vnat' φcon XR XU t ch nul brown iw lh bcl
    aAR aLD bAR bLD sa sb ha hb (fun ir => by
      letI := A.active
      let W := (C R ((sections78 α).obj S)).data k
      let F := originalPeifferLHFibre51 W lh
      exact ordinaryCOSForSameModel_of_publishedUnit53
        (originalPeifferMinimal51 W F) F.minimal.unary
        (OneObjectPresentationPC.signedOrdinaryCOS35FromDocumentedUnit53
          (originalPeifferMinimal51 W F) F.minimal.unary (lit ir)))
    pR pU
  exact (originalRingsOfTwoActualBoothSitesViaCanonicalFour78
    A B sa sb ha hb z hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
    scalar h7 D ch nul cos dr dr' period takE takF).2.2

#print axioms originalTwoContractionsViaTheirActualCoversAndCanonicalFour78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
