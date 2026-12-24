import HigherReconstruction.PaperJoins.Sec078OriginalMarkedVdBAndPushFromSameBirationalGeometry
import HigherReconstruction.PaperJoins.Sec078TrueSameOriginalMorphismFiniteCoverEvidence
import HigherReconstruction.PaperJoins.Sec078OriginalFactorIdealBeforeGeometricComparison

/-! A single original geometric morphism gives both its marked contraction
quotient and the Evidence on the actual finite affine cover. The geometric
hypotheses are the named inputs from Corollary 7.8, not independently chosen
comparison maps or Push/Evidence. Bundling these data prevents repeating the
dependent geometry elaboration in the two-contraction theorem. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark
open AlgebraicGeometry CategoryTheory
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry D5Contact.Formal.Geometry.Height D5Contact.Formal.Geometry.Cech
open PeifferBar.Adjoined.Modifying.OneCurve
open ResidueDual.Node.Chart
open scoped ModuleCat.Algebra

variable {k I : Type} [Field k] [Fintype I]
  {R : CommRingCat.{0}} [Algebra k R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
  {X : Scheme.{0}} [CompactSpace X] {f : X ⟶ Spec R}
  {T N : X.Modules} {E : Equation k I R}

/-- Original two sheaf summands, original geometric birational data and actual
canonical-sheaf vanishing on that same f. No V, Vnat, unit Iso or Push. -/
structure OriginalSameGeometricSide78 (E : Equation k I R) (f : X ⟶ Spec R) (T N : X.Modules) where
  four : Fintype.card I = 4
  normal : Normal R
  epsilon : Spec (NativeSameFFractionRing R) ⟶ X
  square : epsilon ≫ f = Spec.map (nativeSameFFractionMap R)
  finiteO : letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    Module.Finite R (NativeSameFGlobalSectionRing X)
  generic : Function.Injective epsilon.appTop.hom
  loc : NativeSameFOriginalFullPrincipalLocalization f
  i₀ : nativeStructureModule X ⟶ T
  p₀ : T ⟶ nativeStructureModule X
  i₁ : N ⟶ T
  p₁ : T ⟶ N
  aa : i₀ ≫ p₀ = 𝟙 _
  ba : i₁ ≫ p₀ = 0
  ab : i₀ ≫ p₁ = 0
  bb : i₁ ≫ p₁ = 𝟙 _
  tot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 T
  bij : Function.Bijective (fun z : CategoryTheory.End T => ((sections78 f).map z.asHom).hom)
  active : CategoryTheory.End.of (p₁ ≫ i₁) ≠ 0
  primitive : ∀ v : CategoryTheory.End T, v*v=v →
    CategoryTheory.End.of (p₁ ≫ i₁) * v = v →
    v * CategoryTheory.End.of (p₁ ≫ i₁) = v →
    v = 0 ∨ v = CategoryTheory.End.of (p₁ ≫ i₁)
  distinct : ¬ ∃ x y : CategoryTheory.End T,
    y*x = CategoryTheory.End.of (p₀ ≫ i₀) ∧ x*y = CategoryTheory.End.of (p₁ ≫ i₁)
  finiteN : Module.Finite R ((sections78 f).obj N)
  mcmEnd : Depth.AtLeast R (Module.End R (R × (sections78 f).obj N)) 3
  rightGlobal : FiniteRight (Module.End R (R × (sections78 f).obj N))
  omegaB : (Spec R).Modules
  pullO : X.Modules
  omegaX : X.Modules
  eB : nativeStructureModule (Spec R) ≅ omegaB
  eta : NativeActualRelativeSectionUnit f omegaB pullO
  hEta : eta.IsCanonicalPullbackUnit
  nu : pullO ≅ omegaX
  vanishing : letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) omegaX s) :=
        nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) omegaX
      let B := nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) omegaX
      ∀ n, Subsingleton (Coh (delta B.asStrict.edges n) (delta B.asStrict.edges (n+1)))

namespace OriginalSameGeometricSide78
variable (G : OriginalSameGeometricSide78 E f T N)

abbrev factor : Ideal (CategoryTheory.End T) :=
  originalFactorIdeal78 (CategoryTheory.End.of (G.p₀ ≫ G.i₀))

abbrev contraction := CategoryTheory.End T ⧸ G.factor

omit [IsDomain R] [IsNoetherianRing R] in
theorem factor_two_sided : G.factor.IsTwoSided :=
  originalFactorIdeal_isTwoSided78 _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem actualMark :
    letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
    letI : G.factor.IsTwoSided := G.factor_two_sided
    letI : Semiring G.contraction := (Ideal.Quotient.ring G.factor).toSemiring
    ∃ γ : G.contraction ≃ₐ[k] Stable R ((sections78 f).obj N),
      (∀ z : CategoryTheory.End T, γ (Ideal.Quotient.mk G.factor z) =
        Ideal.Quotient.mk (freeIdeal R ((sections78 f).obj N))
          (((sections78 f).map G.p₁).hom.comp
            (((sections78 f).map z.asHom).hom.comp ((sections78 f).map G.i₁).hom))) ∧
      Push R ((sections78 f).obj N) := by
  letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
  letI : G.factor.IsTwoSided := G.factor_two_sided
  letI : Semiring G.contraction := (Ideal.Quotient.ring G.factor).toSemiring
  obtain ⟨_,_,_,γ,read,p⟩ := originalMarkedVdBAndPushFromSameBirationalGeometry78
    (k:=k) f G.epsilon G.square G.normal G.finiteO G.generic G.loc
    G.i₀ G.p₀ G.i₁ G.p₁ G.aa G.ba G.ab G.bb G.tot G.bij G.active G.primitive
    G.distinct G.finiteN G.mcmEnd G.rightGlobal
  exact ⟨γ,read,p⟩

include G in
theorem push : Push R ((sections78 f).obj N) := by
  obtain ⟨_,_,p⟩ := OriginalSameGeometricSide78.actualMark G
  exact p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
def evidence : Four.Evidence E ((sections78 f).obj N) :=
  originalFiniteCoverEvidence78 f (N:=N) E G.four G.normal G.epsilon G.square
    G.finiteO G.generic G.eB G.eta G.hEta G.nu G.vanishing (OriginalSameGeometricSide78.push G)

#print axioms actualMark
#print axioms push
#print axioms evidence
end OriginalSameGeometricSide78
end HigherReconstruction.D5ActualAffine.OriginalCurveMark
end
