import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal
import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior
import HigherReconstruction.DiagonalBRTVCWBoundedMixedSquare

/-! The actual mixed square at every Ω target stage of the original
bounded complexes. The signed target differential is the restriction
of (cast ∘ d_B) tensored to level t and scaled by (-1)^t. This lets
the true normalized coface commute with both actual corners. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularMixed
open BoundedCoh (castComponent)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (internalStage postD preCast move move_comp omegaD_move post_idx pre_idx)
open BoundedSingularExterior (exteriorStage exteriorCast exterior_index)
open BoundedInternal (internalSign)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (internal_sign_diagonal exterior_sign_succ)
open BoundedSourceTensor (sourceD)
open BoundedOmegaDifferential (omegaD)
open GenericTensorDescend (coface)
open GenericRaw (RowAt)
open OmegaCofaceNaturality (coface_post_stage coface_pre_stage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem postD_signed (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    postD k B q p t i = GenericRaw.eps k t •
      atStage k (M:=B.term (idx q p t i)) (N:=B.term (idx (q+1) p t i)) t
        ((castComponent B (post_idx q p t i)).comp (B.cochain.d (idx q p t i))) := by
  change (move k B t (post_idx q p t i)).comp (GenericRaw.eps k t • sourceD k B t (idx q p t i)) = _
  rw [LinearMap.comp_smul]
  exact congrArg (fun F => GenericRaw.eps k t • F)
    (atStage_comp k (M:=B.term (idx q p t i)) (N:=B.term (idx q p t i+1))
      (T:=B.term (idx (q+1) p t i)) t (B.cochain.d (idx q p t i))
      (castComponent B (post_idx q p t i))).symm

private theorem postD_coface (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (a : RowAt k (A.term i) (B.term (idx q p t i)) p t) :
    coface k R (A.term i) (N:=B.term (idx (q+1) p t i)) p t ((postD k B q p t i).comp a) =
      (postD k B q p t i).comp (coface k R (A.term i) p t a) := by
  simp only [postD_signed, LinearMap.smul_comp, map_smul, coface_post_stage]

private theorem post_transport (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t i)) t) :
    exteriorCast k B (q+1) p t i (postD k B q p t i x) =
      postD k B (q+1) (p+1) t i (exteriorCast k B q p t i x) := by
  change move k B t (exterior_index (q+1) p t i)
      (move k B t (post_idx q p t i) (omegaD k B t (idx q p t i) x)) =
    move k B t (post_idx (q+1) (p+1) t i)
      (omegaD k B t (idx (q+1) (p+1) t i) (move k B t (exterior_index q p t i) x))
  simp only [omegaD_move, move_comp]

private theorem pre_transport (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t (i+1))) t) :
    exteriorCast k B (q+1) p t i (preCast k B q p t i x) =
      preCast k B (q+1) (p+1) t i (exteriorCast k B q p t (i+1) x) := by
  change move k B t (exterior_index (q+1) p t i) (move k B t (pre_idx q p t i) x) =
    move k B t (pre_idx (q+1) (p+1) t i) (move k B t (exterior_index q p t (i+1)) x)
  simp only [move_comp]

theorem post_corner (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (a : RowAt k (A.term i) (B.term (idx q p t i)) p t) :
    (exteriorCast k B (q+1) p t i).comp
        (coface k R (A.term i) (N:=B.term (idx (q+1) p t i)) p t ((postD k B q p t i).comp a)) =
      (postD k B (q+1) (p+1) t i).comp
        ((exteriorCast k B q p t i).comp (coface k R (A.term i) p t a)) := by
  rw [postD_coface k A B q p t i a]
  exact LinearMap.ext fun x => post_transport k B q p t i (coface k R (A.term i) p t a x)

theorem pre_corner (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (a : RowAt k (A.term (i+1)) (B.term (idx q p t (i+1))) p t) :
    (exteriorCast k B (q+1) p t i).comp
        (coface k R (A.term i) (N:=B.term (idx (q+1) p t i)) p t
          ((preCast k B q p t i).comp (a.comp (sourceD k A p i)))) =
      (preCast k B (q+1) (p+1) t i).comp
        (((exteriorCast k B q p t (i+1)).comp (coface k R (A.term (i+1)) p t a)).comp
          (sourceD k A (p+1) i)) := by
  rw [show preCast k B q p t i = atStage k (M:=B.term (idx q p t (i+1)))
      (N:=B.term (idx (q+1) p t i)) t (castComponent B (pre_idx q p t i)) from rfl,
    coface_post_stage]
  rw [show sourceD k A p i = atStage k (M:=A.term i) (N:=A.term (i+1)) p (A.cochain.d i) from rfl,
    coface_pre_stage]
  exact LinearMap.ext fun x =>
    pre_transport k B q p t i (coface k R (A.term (i+1)) p t a (sourceD k A (p+1) i x))

theorem mixed_stage_square (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    exteriorStage k (A:=A) (B:=B) (q+1) t (internalStage k (A:=A) (B:=B) q t a) +
      internalStage k (A:=A) (B:=B) (q+1) t (exteriorStage k (A:=A) (B:=B) q t a) = 0 := by
  funext p i
  cases p with
  | zero =>
    simp only [Pi.add_apply, Pi.zero_apply, internalStage, exteriorStage, LinearMap.comp_zero,
      LinearMap.zero_comp, smul_zero, sub_zero, add_zero]
  | succ p =>
    simp only [Pi.add_apply, Pi.zero_apply, internalStage, exteriorStage, map_sub, map_smul,
      LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, post_corner, pre_corner]
    simp only [exterior_sign_succ, internal_sign_diagonal, neg_smul, smul_smul]
    rw [neg_mul, mul_comm (exteriorSign k q) (internalSign k q p), neg_smul]
    abel

#print axioms post_corner
#print axioms pre_corner
#print axioms mixed_stage_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularMixed
end
