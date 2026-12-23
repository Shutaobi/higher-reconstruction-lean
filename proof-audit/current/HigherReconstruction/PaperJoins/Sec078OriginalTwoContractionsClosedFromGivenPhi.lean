import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma
import HigherReconstruction.PaperJoins.Sec078OriginalBasicProjectorsToActualSectionsPushFields
import HigherReconstruction.PaperJoins.Sec078OriginalListedToSupportedLiteralSigma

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
open Push
universe v

variable {k : Type} [Field k] [CharZero k] {R U : CommRingCat.{0}}
  [Algebra k R] [Algebra k U] [IsDomain R] [IsDomain U]
  [IsLocalRing R] [IsLocalRing U] [IsNoetherianRing R] [IsNoetherianRing U]
  [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
  {X X' : Scheme.{0}} (α : X ⟶ Spec R) (β : X' ⟶ Spec U)
  [IsIso (nativeActualRelativeStructureUnit α).toDirectImageHom]
  [IsIso (nativeActualRelativeStructureUnit β).toDirectImageHom]
  {T S : X.Modules} {T' S' : X'.Modules}
  [Algebra k (CategoryTheory.End T)] [Algebra k (CategoryTheory.End T')]
  [Module.Finite R ((sections78 α).obj S)] [Module.Finite U ((sections78 β).obj S')]

omit [IsDomain ↑R] [IsDomain ↑U] in
set_option maxRecDepth 8500 in
set_option maxHeartbeats 2200000 in
/- Input phi is the given ordinary isomorphism of the ORIGINAL contraction
algebras. The ring structures already used to state it do not depend on either
VdB comparison. The target is the closed part of the two chosen enhancements. -/
theorem originalTwoContractionsClosedFromGivenPhi78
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
  (active : (CategoryTheory.End.of (p₁ ≫ i₁)) ≠ 0)
  (prim : ∀ a : CategoryTheory.End T, a*a=a → (CategoryTheory.End.of (p₁ ≫ i₁))*a=a → a*(CategoryTheory.End.of (p₁ ≫ i₁))=a → a=0 ∨ a=(CategoryTheory.End.of (p₁ ≫ i₁)))
  (dist : ¬ ∃ x y : CategoryTheory.End T, y*x=(CategoryTheory.End.of (p₀ ≫ i₀)) ∧ x*y=(CategoryTheory.End.of (p₁ ≫ i₁)))
  (active' : (CategoryTheory.End.of (p₁' ≫ i₁')) ≠ 0)
  (prim' : ∀ a : CategoryTheory.End T', a*a=a → (CategoryTheory.End.of (p₁' ≫ i₁'))*a=a → a*(CategoryTheory.End.of (p₁' ≫ i₁'))=a → a=0 ∨ a=(CategoryTheory.End.of (p₁' ≫ i₁')))
  (dist' : ¬ ∃ x y : CategoryTheory.End T', y*x=(CategoryTheory.End.of (p₀' ≫ i₀')) ∧ x*y=(CategoryTheory.End.of (p₁' ≫ i₁')))
  [_jr : (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀))).IsTwoSided] [_ju : (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀'))).IsTwoSided]
  (φcon :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    letI : Semiring (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))).toSemiring
    (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ≃ₐ[k] (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))))
  (bw :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    Single.Listed k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))))
  (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
  (r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (u : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))
  (pR : HasLiteralPresentation ((sections78 α).obj S) r)
  (pU : HasLiteralPresentation ((sections78 β).obj S') u)
    (K : Periodic.Cat.Perfect.{0,v} k) (L L' : Periodic.Cat.World.{0,v} k)
    {f : (K.perf (full ((C R ((sections78 α).obj S)).data k))).O → L.O} {f' : (K.perf (full ((C U ((sections78 β).obj S')).data k))).O → L'.O}
    {F : Periodic.Cat.Functor (K.perf (full ((C R ((sections78 α).obj S)).data k))).G L.G f} {F' : Periodic.Cat.Functor (K.perf (full ((C U ((sections78 β).obj S')).data k))).G L'.G f'}
    (Q : (K.perf (full ((C R ((sections78 α).obj S)).data k))).O) (Q' : (K.perf (full ((C U ((sections78 β).obj S')).data k))).O)
    (sigR : Periodic.Cat.DG.Strict (K.perf (full ((C R ((sections78 α).obj S)).data k))).B L.B F) (sigU : Periodic.Cat.DG.Strict (K.perf (full ((C U ((sections78 β).obj S')).data k))).B L'.B F')
    (jR : Edge (full ((C R ((sections78 α).obj S)).data k)) ((K.perf (full ((C R ((sections78 α).obj S)).data k))).B.endDG Q)) (jU : Edge (full ((C U ((sections78 β).obj S')).data k)) ((K.perf (full ((C U ((sections78 β).obj S')).data k))).B.endDG Q'))
    (genR : (K.perf (full ((C R ((sections78 α).obj S)).data k))).G.Generator Q) (genU : (K.perf (full ((C U ((sections78 β).obj S')).data k))).G.Generator Q')
    (hR : ∀ n : ℤ, n ≤ 0 → Function.Bijective ((jR.f.thenMap (sigR.endMap Q)).onH n))
    (hU : ∀ n : ℤ, n ≤ 0 → Function.Bijective ((jU.f.thenMap (sigU.endMap Q')).onH n))
    (periodR : L.G.Iso (f Q) (f Q) (-2)) (periodU : L'.G.Iso (f' Q') (f' Q') (-2))
    (ur : (K.model (full ((C R ((sections78 α).obj S)).data k))).Target L.B (f Q)) (uu : (K.model (full ((C U ((sections78 β).obj S')).data k))).Target L'.B (f' Q'))
    {ρ : Periodic.Cat.Rep k R L.O} {ρ' : Periodic.Cat.Rep k U L'.O} {κ : L.O} {κ' : L'.O}
    (g : ρ.Geometry L.G κ) (g' : ρ'.Geometry L'.G κ') :
    Nonempty (Periodic.Cat.Path (L.B.full (L.G.thickOf κ)).world
      (L'.B.full (L'.G.thickOf κ')).world) := by
  letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
  letI : Semiring (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))).toSemiring
  obtain ⟨_,_,_,γR,_⟩ := originalMarkedContraction78
    (k:=k) α i₀ p₀ i₁ p₁ aa ba ab bb tot V vnat
  obtain ⟨_,_,_,γU,_⟩ := originalMarkedContraction78
    (k:=k) β i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V' vnat'
  have a := originalBasicSectionsFields78
    (k:=k) α i₀ p₀ i₁ p₁ aa ba ab bb tot V vnat active prim dist
  have b := originalBasicSectionsFields78
    (k:=k) β i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V' vnat' active' prim' dist'
  letI : Nontrivial ((sections78 α).obj S) := a.1.1
  letI : Nontrivial ((sections78 β).obj S') := b.1.1
  letI : IsEmpty (Corner R ((sections78 α).obj S)) := basic a.1 a.2
  letI : IsEmpty (Corner U ((sections78 β).obj S')) := basic b.1 b.2
  exact originalListedClosedFromLiteralSigma78 ch nul r u pR pU
    ((γR.symm.trans φcon).trans γU) (listed_change γR bw) K L L' Q Q'
    sigR sigU jR jU genR genU hR hU periodR periodU ur uu g g'

#print axioms originalTwoContractionsClosedFromGivenPhi78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
