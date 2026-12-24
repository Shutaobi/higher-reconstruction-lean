import HigherReconstruction.PaperJoins.Sec078OriginalGeometricEndScalarActionAtTrueSectionFunctor
import HigherReconstruction.PaperJoins.Sec078TrueSameFGeometricStructureUnitFromPrincipalLocalization
import HigherReconstruction.PaperJoins.Sec078OriginalBasicProjectorsToActualSectionsPushFields

/-! One actual origin of both the marked contraction quotient and the
modifying module data. The ordinary VdB comparison is supplied by the
same sheaf's natural evaluation with its geometric scalar structure;
the underived free line is supplied by the very same f and its
normal finite birational structure sheaf. No independent V, Vnat,
structural scalar comparison, sheaf unit Iso, or arbitrary Push
is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark
open AlgebraicGeometry CategoryTheory Opposite
open FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry D5Contact.Formal.Geometry.Height
open PeifferBar.Adjoined.Modifying.OneCurve
open scoped ModuleCat.Algebra

variable {k : Type} [Field k] {R : CommRingCat.{0}} [Algebra k R]
  [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
  {X : Scheme.{0}} (f : X ⟶ Spec R)
  {T N : X.Modules}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
/-- The actual original Γ(T) gives the marked quotient on its actual
Γ(N). In addition its original split projectors give the same Push.
The same supplied η, square, R, f and chosen T are used throughout. -/
theorem originalMarkedVdBAndPushFromSameBirationalGeometry78
    (epsilon : Spec (NativeSameFFractionRing R) ⟶ X)
    (square : epsilon ≫ f = Spec.map (nativeSameFFractionMap R))
    (normal : Normal R)
    (finiteO : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
      nativeSameFGlobalStructureAlgebra f
      Module.Finite R (NativeSameFGlobalSectionRing X))
    (generic : Function.Injective epsilon.appTop.hom)
    (loc : NativeSameFOriginalFullPrincipalLocalization f)
    (i₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
    (i₁ : N ⟶ T) (p₁ : T ⟶ N)
    (aa : i₀ ≫ p₀ = 𝟙 _) (ba : i₁ ≫ p₀ = 0)
    (ab : i₀ ≫ p₁ = 0) (bb : i₁ ≫ p₁ = 𝟙 _) (tot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 T)
    (bij : Function.Bijective (fun z : CategoryTheory.End T =>
      ((sections78 f).map z.asHom).hom))
    (active : CategoryTheory.End.of (p₁ ≫ i₁) ≠ 0)
    (primitive : ∀ v : CategoryTheory.End T, v*v=v →
      CategoryTheory.End.of (p₁ ≫ i₁) * v = v →
      v * CategoryTheory.End.of (p₁ ≫ i₁) = v →
      v = 0 ∨ v = CategoryTheory.End.of (p₁ ≫ i₁))
    (distinct : ¬ ∃ x y : CategoryTheory.End T,
      y*x = CategoryTheory.End.of (p₀ ≫ i₀) ∧ x*y = CategoryTheory.End.of (p₁ ≫ i₁))
    (finiteN : Module.Finite R ((sections78 f).obj N))
    (mcmEnd : _root_.HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.AtLeast R (Module.End R (R × (sections78 f).obj N)) 3)
    (rightGlobal : FiniteRight (Module.End R (R × (sections78 f).obj N))) :
    letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
    let e := CategoryTheory.End.of (p₀ ≫ i₀)
    let J := originalFactorIdeal78 e
    ∃ E : CategoryTheory.End T ≃ₐ[k] Module.End R (R × (sections78 f).obj N),
      E e = (C R ((sections78 f).obj N)).e ∧
      ∃ h : J.IsTwoSided,
        letI : J.IsTwoSided := h
        letI : Semiring (CategoryTheory.End T ⧸ J) := (Ideal.Quotient.ring J).toSemiring
        ∃ γ : (CategoryTheory.End T ⧸ J) ≃ₐ[k] Stable R ((sections78 f).obj N),
          (∀ z : CategoryTheory.End T, γ (Ideal.Quotient.mk J z) =
            Ideal.Quotient.mk (freeIdeal R ((sections78 f).obj N))
              (((sections78 f).map p₁).hom.comp
                (((sections78 f).map z.asHom).hom.comp ((sections78 f).map i₁).hom))) ∧
          Push R ((sections78 f).obj N) := by
  letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
  letI : IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom :=
    originalStructureUnitIsoOfSameBirationalData78 f epsilon square normal finiteO generic loc
  let V := originalVdBSectionsEquivFromGeometricScalars78 (k:=k) f T bij
  have vn (z : CategoryTheory.End T) : V z = ((sections78 f).map z.asHom).hom :=
    originalVdBSectionsEquivFromGeometricScalars_apply78 (k:=k) f T bij z
  obtain ⟨E,mark,h,γ,read⟩ := originalMarkedContraction78
    (k:=k) f i₀ p₀ i₁ p₁ aa ba ab bb tot V vn
  have basic := originalBasicSectionsFields78
    (k:=k) f i₀ p₀ i₁ p₁ aa ba ab bb tot V vn active primitive distinct
  exact ⟨E,mark,h,γ,read,⟨finiteN,basic.1,basic.2,mcmEnd,rightGlobal⟩⟩

#print axioms originalMarkedVdBAndPushFromSameBirationalGeometry78
end HigherReconstruction.D5ActualAffine.OriginalCurveMark
end
