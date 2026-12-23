import HigherReconstruction.PaperJoins.Sec078OriginalContractionAlgebraLociFromVdBPushSingleBW
import HigherReconstruction.PaperJoins.Sec054FiniteOriginalContractionFixedPhi
import HigherReconstruction.JMActual
import HigherReconstruction.JCRaw
import HigherReconstruction.JKOriginal
import HigherReconstruction.GZLiteralFullPresentation
import HigherReconstruction.NBRoot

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

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 140000 in
/- The two scheme-contraction marks are obtained from the original sections.
BW is its one documented conditional application to the left actual contraction.
In the finite branch the given ordinary map lifts; in the other branch we forget
which ordinary automorphism was induced. The SAME unpointed zigzag is the input
of originalTwoBoothSitesFullPathOfZigzag53. -/
theorem originalTwoContractionsFullZigzagFromGivenPhi78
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
  (iw : NCCR.IW.Criterion k) (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k) :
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
    let F := originalPeifferLHFibre51 ((C R ((sections78 α).obj S)).data k) lh
    ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R ((sections78 α).obj S)).data k) F) F.minimal.unary) →
  (¬ Isolated R → Blocks.Provides ((sections78 α).obj S) XR.input.res) →
  (¬ Isolated U → Blocks.Provides ((sections78 β).obj S') XU.input.res) →
    Nonempty (COS.Zigzag (full ((C R ((sections78 α).obj S)).data k)) (full ((C U ((sections78 β).obj S')).data k))) := by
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
  intro aAR aLD bAR bLD sa sb ha hb cos pR pU
  letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
  letI : Semiring (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))).toSemiring
  obtain ⟨_,_,_,γR,_⟩ := originalMarkedContraction78
    (k:=k) α i₀ p₀ i₁ p₁ aa ba ab bb tot V vnat
  obtain ⟨_,_,_,γU,_⟩ := originalMarkedContraction78
    (k:=k) β i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V' vnat'
  have sw := originalContractionAlgebraBranch78 α β i₀ p₀ i₁ p₁ aa ba ab bb tot
    i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V vnat V' vnat' φcon XR.input XU.input t
  rcases sw.2.2.2 (fun nf => brown (mt sw.1.mpr nf)) with h | h
  · obtain ⟨hf,ir,iu⟩ := h
    obtain ⟨z,_mark⟩ := originalFiniteContractionFixedPhi54 A B γR φcon γU hf
      (aAR ir) (aLD ir) (bAR iu) (bLD iu) iw (FiniteQuotient.Recognition.rootCondition nul)
      lh bcl sa sb ha hb (cos ir)
    exact ⟨z⟩
  · obtain ⟨_nf,ir,iu,l⟩ := h
    let φ := (γR.symm.trans φcon).trans γU
    letI := residueFinite XR.input.res
    letI := residueFinite XU.input.res
    have lR := listed_change γR l
    have lU := listed_change φ lR
    have pr := Blocks.original inferInstance XR.input.res (FiniteQuotient.Recognition.rootCondition nul) lR (pR ir)
    have pu := Blocks.original inferInstance XU.input.res (FiniteQuotient.Recognition.rootCondition nul) lU (pU iu)
    obtain ⟨_raw,over⟩ := nonisolated φ ch nul XR.input.res XU.input.res
      lR (pr.full XR.input.res) (pu.full XU.input.res)
    obtain ⟨z,_mark⟩ := over
    exact ⟨z⟩

#print axioms originalTwoContractionsFullZigzagFromGivenPhi78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
