import HigherReconstruction.DiagonalBRTVCWOmegaTopCofaceRelative31
import HigherReconstruction.DiagonalBRTVCWProjectiveBarPrimitive31

/-! Strip a positive top arity of a primitive for an ordinary boundary by subtracting a boundary on the actual
total Ω-stage complex. The primitive is concentrated in the previous
column. Strictly higher columns are unchanged, including all degrees
of the same bounded source and Ω target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open BoundedSingularStage (Carrier idx)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularInternal (internalStage)
open BoundedSingularExterior (exterior_index exteriorCast exteriorStage)
open BoundedExterior (exteriorSign)
open GenericRaw (RowAt)
open GenericTensorDescend (coface)
open OmegaCofaceNaturality (coface_post_stage)
open FreeLineBar31 (coface_projective_closed_primitive31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem uncast_coface_boundary31 (q : ℤ) (p t : ℕ) (i : ℤ)
    [Module.Projective R (A.term i).M]
    (g : RowAt k (A.term i) (B.term (idx (q+1) (p+1) t i)) (p+1) t)
    (hg : coface k R (A.term i) (N:=B.term (idx (q+1) (p+1) t i)) (p+1) t g = 0) :
    ∃ x : RowAt k (A.term i) (B.term (idx q p t i)) p t,
      exteriorSign k q • (exteriorCast k B q p t i).comp
        (coface k R (A.term i) (N:=B.term (idx q p t i)) p t x) = g := by
  let g₀ : RowAt k (A.term i) (B.term (idx q p t i)) (p+1) t :=
    (exteriorUncast31 k B q p t i).comp g
  have hg₀ : coface k R (A.term i) (N:=B.term (idx q p t i)) (p+1) t g₀ = 0 := by
    change coface k R (A.term i) (N:=B.term (idx q p t i)) (p+1) t
      ((atStage k (M:=B.term (idx (q+1) (p+1) t i)) (N:=B.term (idx q p t i)) t
        (BoundedCoh.castComponent B (exterior_index q p t i).symm)).comp g) = 0
    rw [coface_post_stage, hg, LinearMap.comp_zero]
  obtain ⟨h,hh⟩ := coface_projective_closed_primitive31 k R p t g₀ hg₀
  refine ⟨exteriorSign k q • h, ?_⟩
  rw [map_smul, hh, LinearMap.comp_smul, smul_smul, exterior_sign_square31, one_smul]
  apply LinearMap.ext
  intro z
  exact exterior_cast_uncast31 k B q p t i (g z)

private def oneArity31 (q : ℤ) (n t : ℕ)
    (x : ∀ i : ℤ, RowAt k (A.term i) (B.term (idx q n t i)) n t) : Carrier k A B t q :=
  fun p i => if e : p = n then (by subst p; exact x i) else 0

private theorem oneArity_at31 (q : ℤ) (n t : ℕ)
    (x : ∀ i : ℤ, RowAt k (A.term i) (B.term (idx q n t i)) n t) (i : ℤ) :
    oneArity31 k q n t x n i = x i := by
  simp only [oneArity31, dite_true]

private theorem oneArity_off31 (q : ℤ) (n t : ℕ)
    (x : ∀ i : ℤ, RowAt k (A.term i) (B.term (idx q n t i)) n t)
    (p : ℕ) (hp : p ≠ n) (i : ℤ) : oneArity31 k q n t x p i = 0 := by
  simp only [oneArity31, dif_neg hp]

theorem strip_top_arity_relative31 (q : ℤ) (n t : ℕ) (a : Carrier k A B t (q+1))
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M)
    (hd : aboveZero31 k (stageDifferential k (A:=A) (B:=B) (q+1) t a) 0) (hs : aboveZero31 k a (n+1)) :
    ∃ y : Carrier k A B t q, aboveZero31 k (a - stageDifferential k (A:=A) (B:=B) q t y) n := by
  classical
  have hw (i : ℤ) : ∃ x : RowAt k (A.term i) (B.term (idx q n t i)) n t,
      exteriorSign k q • (exteriorCast k B q n t i).comp
        (coface k R (A.term i) (N:=B.term (idx q n t i)) n t x) = a (n+1) i := by
    letI : Module.Projective R (A.term i).M := hP i
    exact uncast_coface_boundary31 k q n t i (a (n+1) i)
      (top_coface_of_arityzero_d31 k (q+1) t (n+1) a hd hs i)
  choose x hx using hw
  let y := oneArity31 k q n t x
  refine ⟨y, ?_⟩
  intro p hp i
  change a p i - stageDifferential k (A:=A) (B:=B) q t y p i = 0
  cases p with
  | zero => omega
  | succ p =>
    have hi : internalStage k (A:=A) (B:=B) q t y (p+1) i = 0 := by
      apply internal_zero_at_arity31 k q (p+1) t y _ i
      exact fun j => oneArity_off31 k q n t x (p+1) (by omega) j
    change a (p+1) i - (internalStage k (A:=A) (B:=B) q t y (p+1) i +
      exteriorStage k (A:=A) (B:=B) q t y (p+1) i) = 0
    rw [hi, zero_add]
    by_cases hp' : p = n
    · subst p
      have hy : y n i = x i := oneArity_at31 k q n t x i
      rw [exteriorStage, hy, hx i, sub_self]
    · have hy : y p i = 0 := oneArity_off31 k q n t x p hp' i
      rw [hs (p+1) (by omega) i, exteriorStage, hy,
        map_zero, LinearMap.comp_zero, smul_zero, sub_zero]

#print axioms strip_top_arity_relative31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
