import HigherReconstruction.PaperJoins.Sec053ActualHomEquivalenceUsesDocumentedSingletonUnit
import HigherReconstruction.PaperJoins.Sec053PublishedCOS35UnitSuppliesBasedSameModel
import HigherReconstruction.PaperJoins.Sec078OriginalTwoSchemesReconstructTheirActualCompleteBaseRings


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
  {X X' : Scheme.{0}} (α : X ⟶ Spec R) (β : X' ⟶ Spec U)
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
universe z
variable {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Corollary 7.8, relative to the one-sided geometric and literature data.
The only input between the two schemes is their ordinary contraction-algebra
isomorphism. No selected isomorphism of residue objects or rings, no separate
stable-algebra comparison, and no dg route is an input. -/
theorem originalTwoContractionsBasesAfterDocumentedUnit78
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
  (XR : Four.Evidence E ((sections78 α).obj S)) (XU : Four.Evidence E' ((sections78 β).obj S')) (t : IW223.{0})
  (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
  (brown :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    ¬ Isolated R → Single.Listed k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))))
  (iw : NCCR.IW.Criterion k) (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
  {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
  (μ : Star.Analytic Zf kw) (D : ResidueDual.Node.Chart.Core (k':=kw) k)
  (graph : Graph.COS41.{0,0} kw)
  (dr : (E.split m).normalized.o.isSome = true → DRComponentInput kw (E.split m).normalized.residual)
  (hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 m) (E.paletteA5 m kw))
  (dr' : DR22 (E.paletteA5 m kw) (E.orderA5 m) (width (E.split m).normalized.residual)) :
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
  Four.Models.Classification E sa.sg sa.Γ → Four.Models.Classification E' sb.sg sb.Γ →
  (E.split m).normalized.chart.Presentation P → (E'.split m).normalized.chart.Presentation P →
    Nonempty (R ≃ₐ[k] U) := by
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
  intro aAR aLD bAR bLD sa sb ha hb lit pR pU oa ob cA cB
  exact originalTwoContractionsReconstructActualBases78
    (E:=E) (E':=E') (K:=K) (m:=m) α β
    i₀ p₀ i₁ p₁ aa ba ab bb tot i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot'
    V vnat V' vnat' φcon XR XU t ch nul brown iw lh bcl
    (P:=P) μ D graph dr hA5 dr'
    aAR aLD bAR bLD sa sb ha hb (fun ir => by
      letI := A.active
      let W := (C R ((sections78 α).obj S)).data k
      let F := originalPeifferLHFibre51 W lh
      exact ordinaryCOSForSameModel_of_publishedUnit53
        (originalPeifferMinimal51 W F) F.minimal.unary
        (OneObjectPresentationPC.signedOrdinaryCOS35FromDocumentedUnit53
          (originalPeifferMinimal51 W F) F.minimal.unary (lit ir)))
    pR pU oa ob cA cB

#check @originalTwoContractionsBasesAfterDocumentedUnit78
#print axioms originalTwoContractionsBasesAfterDocumentedUnit78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
