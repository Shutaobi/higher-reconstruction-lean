import HigherReconstruction.DiagonalBRTVCWBoundedSourceTensor
import HigherReconstruction.DiagonalBRTVSYStalkStageAction
import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-! The actual Ω_nc^t target-stage differential on every bounded source
term, with its sign and the twisted action (8.1). The index i is the
original, unshifted B degree; its Ω-degree is i-t. The terms at positive
t are not assumed to be finitely generated over R. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedOmegaDifferential
open scoped TensorProduct
open BoundedSourceTensor (sourceD sourceD_sq sourceD_prepend)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

/-- Applying an original R-linear term map below all suspended letters
commutes with their actual, nontrivial Ω-action. -/
theorem stageMap_acts (f : M.M →ₗ[R] N.M) (p : ℕ) (r : R) :
    (atStage k (M:=M) (N:=N) p f).comp (StalkStages.acts k M p r) =
      (StalkStages.acts k N p r).comp (atStage k (M:=M) (N:=N) p f) := by
  induction p generalizing r with
  | zero => exact LinearMap.ext fun x => f.map_smul r x
  | succ p ih =>
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M p) ?_
    intro a x
    obtain ⟨s, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
    have hs : atStage k (M:=M) (N:=N) p f (StalkStages.acts k M p s x) =
        StalkStages.acts k N p s (atStage k (M:=M) (N:=N) p f x) :=
      LinearMap.congr_fun (ih s) x
    change atStage k (M:=M) (N:=N) (p+1) f
        (StalkStages.acts k M (p+1) r (letter k s ⊗ₜ[k] x)) =
      StalkStages.acts k N (p+1) r (atStage k (M:=M) (N:=N) (p+1) f (letter k s ⊗ₜ[k] x))
    rw [StalkStages.acts_step k M p r s x]
    simp only [map_sub, atStage_next, transition_pure]
    rw [StalkStages.acts_step k N p r s, hs]

/-- Iterating Section 8's shifted differential multiplies the actual
tensored differential by (-1)^t. -/
def omegaD (B : BoundedCoh R) (t : ℕ) (i : ℤ) :
    stage k (B.term i) t →ₗ[k] stage k (B.term (i+1)) t :=
  GenericRaw.eps k t • sourceD k B t i

theorem omegaD_square (B : BoundedCoh R) (t : ℕ) (i : ℤ) (x : stage k (B.term i) t) :
    omegaD k B t (i+1) (omegaD k B t i x) = 0 := by
  simp only [omegaD, LinearMap.smul_apply, map_smul, sourceD_sq, smul_zero]

theorem omegaD_acts (B : BoundedCoh R) (t : ℕ) (i : ℤ) (r : R) (x : stage k (B.term i) t) :
    omegaD k B t i (StalkStages.acts k (B.term i) t r x) =
      StalkStages.acts k (B.term (i+1)) t r (omegaD k B t i x) := by
  have hs : sourceD k B t i (StalkStages.acts k (B.term i) t r x) =
      StalkStages.acts k (B.term (i+1)) t r (sourceD k B t i x) :=
    LinearMap.congr_fun (stageMap_acts k (M:=B.term i) (N:=B.term (i+1)) (B.cochain.d i) t r) x
  simp only [omegaD, LinearMap.smul_apply, map_smul, hs]

/-- Adding one target letter strictly changes the sign of the actual
target differential, as needed for the (9.1) transition. -/
theorem omegaD_prepend (B : BoundedCoh R) (t : ℕ) (i : ℤ)
    (a : Reduced k R) (x : stage k (B.term i) t) :
    omegaD k B (t+1) i (a ⊗ₜ[k] x) = -(a ⊗ₜ[k] omegaD k B t i x) := by
  simp only [omegaD, LinearMap.smul_apply, LinearMap.neg_apply, sourceD_prepend, GenericRaw.eps_succ,
    neg_smul, TensorProduct.tmul_smul]

#print axioms stageMap_acts
#print axioms omegaD_square
#print axioms omegaD_acts
#print axioms omegaD_prepend
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedOmegaDifferential
end
