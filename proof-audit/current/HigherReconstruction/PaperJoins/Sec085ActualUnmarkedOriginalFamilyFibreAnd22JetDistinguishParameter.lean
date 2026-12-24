import HigherReconstruction.PaperJoins.Sec081ActualCompletedFourVariableFamilyFibreKernel
import HigherReconstruction.D5GeoJetIntrinsic

/-! Separation on the actual simultaneous four-variable family before choosing
any representation, contracting module, ring isomorphism, marking or coordinates
of a proposed comparison. The 22-jets are cut by the four literal axis sections.
They are not jets built afresh in two unrelated abstract local rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open Singular
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 450000
universe u
variable {K : Type u} [Field K]

abbrev originalParameterFibre85 (c : K) :=
  FamilySurface81 K ⧸ (Ideal.span {fullOriginalHypersurface81} ⊔ Ideal.span {closedParameter81 c})

def originalFibreCoefficients85 (c : K) : Algebra K (originalParameterFibre85 c) :=
  ((Ideal.Quotient.mk _).comp (surfaceScalars81 (K:=K))).toAlgebra
attribute [local instance] originalFibreCoefficients85

abbrev originalFamilyVertexIdeal85 (c : K) : Ideal (originalParameterFibre85 c) :=
  Ideal.span (Set.range fun j : V => Ideal.Quotient.mk _ (MvPowerSeries.X j : FamilySurface81 K))

variable [CharZero K]

-- The previously available comparison was only a ring equivalence.
-- Use its value on constants to make the base field literal.
def originalFibreOverCoefficients85 (c : K) : originalParameterFibre85 c ≃ₐ[K] Local.BaseRing c where
  __ := originalClosedFibreEquiv81 c
  commutes' := by
    intro b
    change originalClosedFibreEquiv81 c (Ideal.Quotient.mk _ (surfaceScalars81 b)) =
      Ideal.Quotient.mk _ (MvPowerSeries.C b)
    rw [originalClosedFibreEquivOnRepresentatives81]
    simp [evaluateClosedSurface81, surfaceScalars81]

theorem originalFibreTransportsAllFourAxesIdeal85 (c : K) :
    (originalFamilyVertexIdeal85 c).map (originalFibreOverCoefficients85 c).toRingEquiv.toRingHom =
      Affine.maximal c := by
  unfold originalFamilyVertexIdeal85 Affine.maximal Singular.ordinary
  rw [Ideal.map_span, Ideal.map_span]
  apply congrArg Ideal.span
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨MvPowerSeries.X j, ⟨j,rfl⟩, (originalClosedFibreEquivOnAxes81 c j).symm⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨Ideal.Quotient.mk _ (MvPowerSeries.X j), ⟨j,rfl⟩,
      originalClosedFibreEquivOnAxes81 c j⟩

abbrev OriginalTotalFamilyJet85 (c : K) := originalParameterFibre85 c ⧸ originalFamilyVertexIdeal85 c ^ 23

def originalJetOverCoefficients85 (c : K) : OriginalTotalFamilyJet85 c ≃ₐ[K] Jets22.Germ c := by
  apply Ideal.quotientEquivAlg _ _ (originalFibreOverCoefficients85 c)
  rw [Ideal.map_pow]
  exact congrArg (fun I : Ideal (Local.BaseRing c) =>
    (I ^ (23 : ℕ) : Ideal (Local.BaseRing c))) (originalFibreTransportsAllFourAxesIdeal85 c).symm

theorem originalTotalFamilyFibresDistinguishedWithoutMark85 (c d : K) :
    (Nonempty (originalParameterFibre85 c ≃ₐ[K] originalParameterFibre85 d) ↔ c = d) ∧
    (Nonempty (OriginalTotalFamilyJet85 c ≃ₐ[K] OriginalTotalFamilyJet85 d) ↔ c = d) := by
  constructor
  · constructor
    · rintro ⟨e⟩
      exact Jets22.completed_iff.mp ⟨((originalFibreOverCoefficients85 c).symm.trans e).trans
        (originalFibreOverCoefficients85 d)⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl⟩
  · constructor
    · rintro ⟨e⟩
      exact Jets22.intrinsic_iff.mp ⟨((originalJetOverCoefficients85 c).symm.trans e).trans
        (originalJetOverCoefficients85 d)⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl⟩

#print axioms originalTotalFamilyFibresDistinguishedWithoutMark85
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
