import HigherReconstruction.HR42BoothCeActualFixedTerms
import HigherReconstruction.HR42BoothCeRawConvolution
import HigherReconstruction.PCWordDiff

/-! On the same h-word quotient, reconstruct the complete right-e
bar chain, including degree zero Ae and the actual augmented
differential. There is no derived-Hom claim in this module. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

abbrev boothCeFixedTerm (n : ℕ) := ↥(X.piece n ⊓ boothCeRightFixed X)

private theorem boothCeCoeff_injective (hc : Function.Bijective (scalar R X)) : Function.Injective X.i := by
  intro a b h
  apply (normal R X hc 0).injective
  exact Subtype.ext h

def boothCeZeroRead : N R X →ₗ[k] boothCeFixedTerm X 0 :=
  (enc R X 0).codRestrict _ (fun t => ⟨enc_piece R X 0 t, enc_fix R X 0 t⟩)

def boothCeZeroTermEquiv (hc : Function.Bijective (scalar R X)) : N R X ≃ₗ[k] boothCeFixedTerm X 0 :=
  LinearEquiv.ofBijective (boothCeZeroRead R X) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact boothCeCoeff_injective R X hc (congrArg Subtype.val h)
    · intro z
      let w : X.piece 0 := ⟨z.val, z.property.1⟩
      let a : Λ := (normal R X hc 0).symm w
      have ha : X.i a = z.val := congrArg Subtype.val ((normal R X hc 0).apply_symm_apply w)
      have he : a * X.e = a := by
        apply boothCeCoeff_injective R X hc
        rw [map_mul, ha]
        exact z.property.2
      exact ⟨⟨a,he⟩,Subtype.ext ha⟩)

def boothCeAllTermEquiv (hc : Function.Bijective (scalar R X)) : ∀ n, Term k R (N R X) n ≃ₗ[k] boothCeFixedTerm X n
  | 0 => boothCeZeroTermEquiv R X hc
  | n+1 => boothCePositiveTermEquiv R X hc n

theorem boothCeAllTermEquiv_val (hc : Function.Bijective (scalar R X)) (n : ℕ) (t : Term k R (N R X) n) :
    (boothCeAllTermEquiv R X hc n t).val = enc R X n t := by
  cases n with
  | zero => rfl
  | succ n => exact boothCePositiveTermEquiv_val R X hc n t

def boothCeRawDown (n : ℕ) : boothCeFixedTerm X (n+1) →ₗ[k] boothCeFixedTerm X n :=
  (X.d.comp (X.piece (n+1) ⊓ boothCeRightFixed X).subtype).codRestrict _ (fun t => by
    let z : ↥(boothCeRightFixed X) := ⟨t.val, t.property.2⟩
    exact ⟨X.d_piece (n+1) t.val t.property.1, (boothCeRawDifferential X z).property⟩)

theorem boothCeAllTermEquiv_D (hc : Function.Bijective (scalar R X)) (n : ℕ) (t : Term k R (N R X) (n+1)) :
    boothCeRawDown X n (boothCeAllTermEquiv R X hc (n+1) t) =
      boothCeAllTermEquiv R X hc n (D k R (N R X) n t) := by
  apply Subtype.ext
  change X.d (boothCeAllTermEquiv R X hc (n+1) t).val =
    (boothCeAllTermEquiv R X hc n (D k R (N R X) n t)).val
  rw [boothCeAllTermEquiv_val, boothCeAllTermEquiv_val, d_enc]

#print axioms boothCeZeroTermEquiv
#print axioms boothCeAllTermEquiv_D
end HigherReconstruction.PCTensor.Words
end
