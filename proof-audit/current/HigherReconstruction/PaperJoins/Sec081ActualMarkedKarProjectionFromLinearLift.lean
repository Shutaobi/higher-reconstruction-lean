import HigherReconstruction.PaperJoins.Sec081NativeExistingWeylNormalizerSignedMatrix
import HigherReconstruction.PaperJoins.Sec081KarMarkedFromFiveSourceCoordinates81

/-! The actual five-coordinate compatibility of the normalized named
Cartan source, rather than supplying that normalized compatibility.
The input is a linear read of the original KLM/Schwarz lift. The signed
matrix theorem computes a permutation and signs; the inverse
substitution is applied to the original raw source projection.
Nothing asserts that different chambers have identical resolutions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalWireBase
open KMActualCartan81 KarMarkedSourceIso81
open scoped BigOperators
set_option autoImplicit false

abbrev D5OriginalComplexCartan81 := MvPolynomial (Fin 5) ℂ

def actualD5InverseSignedCartanSubstitution81 (c : ℂ) (p : Equiv.Perm (Fin 5))
    (e : Fin 5 → ℤ) : D5OriginalComplexCartan81 →+* D5OriginalComplexCartan81 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C (c⁻¹*(e j:ℂ))*MvPolynomial.X (p j))

private theorem actualD5InverseSignedCartanSubstitutionC81
    (c : ℂ) (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) (a : ℂ) :
    actualD5InverseSignedCartanSubstitution81 c p e (MvPolynomial.C a) =
      MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ _

private theorem actualD5InverseSignedCartanSubstitutionX81
    (c : ℂ) (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) (j : Fin 5) :
    actualD5InverseSignedCartanSubstitution81 c p e (MvPolynomial.X j) =
      MvPolynomial.C (c⁻¹*(e j:ℂ))*MvPolynomial.X (p j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- On the actual five generators the inverse of a computed signed
scalar matrix gives the normalized Cartan read. The hypotheses are the
ordinary linear read of L, not the desired normalized equality. -/
theorem actualD5InverseCartanReadOfSignedColumns81
    {A : Type*} [CommRing A]
    (raw original : D5OriginalComplexCartan81 →+* A)
    (L : Fin 5 → Fin 5 → ℂ) (c : ℂ) (hc : c≠0)
    (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) (he : ∀ j,e j=1 ∨ e j= -1)
    (hL : ∀ i j,L i j=c*(if i=p j then (e j:ℂ) else 0))
    (hC : ∀ a,raw (MvPolynomial.C a)=original (MvPolynomial.C a))
    (hX : ∀ i, raw (MvPolynomial.X i)=
      ∑ j,original (MvPolynomial.C (L i j))*original (MvPolynomial.X j)) :
    raw.comp (actualD5InverseSignedCartanSubstitution81 c p e)=original := by
  classical
  have hread (j : Fin 5) : raw (MvPolynomial.X (p j)) =
      original (MvPolynomial.C (c*(e j:ℂ)))*original (MvPolynomial.X j) := by
    rw [hX (p j),Finset.sum_eq_single j]
    · rw [hL,if_pos rfl]
    · intro i _ hi
      have hne : p j≠p i := fun h => hi ((p.injective h).symm)
      rw [hL (p j) i,if_neg hne,mul_zero,map_zero,map_zero,zero_mul]
    · simp
  apply MvPolynomial.ringHom_ext
  · intro a
    change raw (actualD5InverseSignedCartanSubstitution81 c p e (MvPolynomial.C a))=_
    rw [actualD5InverseSignedCartanSubstitutionC81,hC]
  · intro j
    change raw (actualD5InverseSignedCartanSubstitution81 c p e (MvPolynomial.X j))=_
    rw [actualD5InverseSignedCartanSubstitutionX81,map_mul,hC,hread j]
    have he' : (e j:ℂ)^2=1 := by rcases he j with z|z <;> norm_num [z]
    have hunit : (c⁻¹*(e j:ℂ))*(c*(e j:ℂ))=1 := by
      calc
        _ = (c⁻¹*c)*(e j:ℂ)^2 := by ring
        _ = _ := by simp [hc,he']
    calc
      _ = original (MvPolynomial.C ((c⁻¹*(e j:ℂ))*(c*(e j:ℂ))))*
          original (MvPolynomial.X j) := by
        simp only [map_mul]
        ring
      _ = _ := by rw [hunit,map_one,map_one,one_mul]

/-- The actual KLM linear comparison now produces normalized reads
without an assumed agreement of their five generators. -/
theorem actualD5NormalizedCartanReadFromRawLinearNormalizer81
    {A : Type*} [CommRing A]
    (raw original : D5OriginalComplexCartan81 →+* A)
    (L : Weyl.GL ℂ) (normalizes : Weyl.Normalizes L)
    (hC : ∀ a,raw (MvPolynomial.C a)=original (MvPolynomial.C a))
    (hX : ∀ i, raw (MvPolynomial.X i)=
      ∑ j,original (MvPolynomial.C (actualD5NativeLinearLiftMatrix81 L i j))*original (MvPolynomial.X j)) :
    ∃ (c : ℂ),c≠0 ∧ ∃ (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ),
      (∀ j,e j=1 ∨ e j= -1) ∧
      (∀ i j,actualD5NativeLinearLiftMatrix81 L i j=c*(if i=p j then (e j:ℂ) else 0)) ∧
      raw.comp (actualD5InverseSignedCartanSubstitution81 c p e)=original := by
  obtain ⟨c,p,e,hc,he,hL⟩ := actualD5NativeLinearNormalizerSignedMatrix81 L normalizes
  exact ⟨c,hc,p,e,he,hL,actualD5InverseCartanReadOfSignedColumns81 raw original
    (actualD5NativeLinearLiftMatrix81 L) c hc p e he hL hC hX⟩

/-- Literal HΓ projection of a genuine given source: before and after
normalization keep the same carrier and the same raw projection. -/
def actualD5KarRawParameterRead81 (G : OverWire ℂ)
    (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ))) :=
  (nativeActualContractionGammaHom ρ).comp
    (originalKMFullAffineMomentBaseAlgEquiv ℂ).symm.toRingEquiv.toRingHom

def actualD5KarOriginalParameterRead81 (G : OverWire ℂ) :=
  (nativeActualContractionGammaHom G.wire).comp (originalBToSurface ℂ)

def actualD5NormalizedNamedParameterProjection81 (G : OverWire ℂ)
    (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ)))
    (c : ℂ) (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) :
    G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ)) :=
  let θ := originalKMFullAffineMomentBaseAlgEquiv ℂ
  ρ ≫ Spec.map (CommRingCat.ofHom (θ.symm.toRingEquiv.toRingHom.comp
    ((actualD5InverseSignedCartanSubstitution81 c p e).comp θ.toRingEquiv.toRingHom)))

/-- Direct specialization to the exact source coefficient map consumed
by the strict 1388 readNamedKarFromCoefficients; no replacement U or
assumed normalized wire isomorphism. -/
theorem actualD5NormalizedRawProjectionCoefficientEquality81
    (G : OverWire ℂ) (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ)))
    (c : ℂ) (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hEq : (actualD5KarRawParameterRead81 G ρ).comp
      (actualD5InverseSignedCartanSubstitution81 c p e)=
        actualD5KarOriginalParameterRead81 G) :
    ∀ b : OriginalParameters ℂ,
      nativeActualContractionGammaHom (actualD5NormalizedNamedParameterProjection81 G ρ c p e)
        ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b)=
      nativeActualContractionGammaHom G.wire (originalBToSurface ℂ b) := by
  intro b
  rw [actualD5NormalizedNamedParameterProjection81,nativeActualContractionGammaHom_compSpecMap]
  change nativeActualContractionGammaHom ρ
    ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm
      ((actualD5InverseSignedCartanSubstitution81 c p e)
        ((originalKMFullAffineMomentBaseAlgEquiv ℂ)
          ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b))))=_
  rw [AlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun hEq b

/-- Output precisely the marked normalized source projection and all
of its actual coefficient reads, ready for the existing construction
from the independent named basic generator on this normalized model. -/
theorem actualD5NormalizeNamedKarProjectionFromLinearLift81
    (G : OverWire ℂ) (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ)))
    (L : Weyl.GL ℂ) (normalizes : Weyl.Normalizes L)
    (hC : ∀ a,actualD5KarRawParameterRead81 G ρ (MvPolynomial.C a)=
      actualD5KarOriginalParameterRead81 G (MvPolynomial.C a))
    (hX : ∀ i,actualD5KarRawParameterRead81 G ρ (MvPolynomial.X i)=
      ∑ j,actualD5KarOriginalParameterRead81 G (MvPolynomial.C (actualD5NativeLinearLiftMatrix81 L i j))*
        actualD5KarOriginalParameterRead81 G (MvPolynomial.X j)) :
    ∃ (c : ℂ),c≠0 ∧ ∃ (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ),
      (∀ j,e j=1 ∨ e j= -1) ∧
      (∀ i j,actualD5NativeLinearLiftMatrix81 L i j=c*(if i=p j then (e j:ℂ) else 0)) ∧
      ∀ b : OriginalParameters ℂ,
        nativeActualContractionGammaHom (actualD5NormalizedNamedParameterProjection81 G ρ c p e)
          ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b)=
        nativeActualContractionGammaHom G.wire (originalBToSurface ℂ b) := by
  obtain ⟨c,hc,p,e,he,hL,hEq⟩ := actualD5NormalizedCartanReadFromRawLinearNormalizer81
    (actualD5KarRawParameterRead81 G ρ) (actualD5KarOriginalParameterRead81 G)
    L normalizes hC hX
  exact ⟨c,hc,p,e,he,hL,actualD5NormalizedRawProjectionCoefficientEquality81 G ρ c p e hEq⟩

#print axioms actualD5InverseCartanReadOfSignedColumns81
#print axioms actualD5NormalizedCartanReadFromRawLinearNormalizer81
#print axioms actualD5NormalizedRawProjectionCoefficientEquality81
#print axioms actualD5NormalizeNamedKarProjectionFromLinearLift81
end HigherReconstruction.D5ActualAffine
end
