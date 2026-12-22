import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreLocal31

/-! Original signed (9.1) transition compatibility of precomposition,
on the fixed-stage preChain defined in the local module. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPreStage
open DiagonalTower (Chain)
open BoundedSingularStage (Carrier transitionStage)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (internalStage_apply internalStage)
open BoundedSingularExterior (exteriorStage)
open BoundedSourceTensor (sourceD sourceChain)
open OmegaCofaceNaturality (coface_pre_stage)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private theorem prepend_pre {M N T : Coh R} (p t : ℕ) (f : M.M →ₗ[R] N.M)
    (a : RowAt k N T p t) :
    GenericRaw.prepend k (M:=M) (N:=T) p t (a.comp (atStage k (M:=M) (N:=N) p f)) =
      (GenericRaw.prepend k (M:=N) (N:=T) p t a).comp (atStage k (M:=M) (N:=N) (p+1) f) := by
  apply GenericTensorDescend.ext_packed k R M (stage k T (t+1)) (p+1)
  intro w x
  change GenericRaw.prepend k (M:=M) (N:=T) p t (a.comp (atStage k (M:=M) (N:=N) p f))
      (GenericRaw.pack k M (p+1) w x) =
    GenericRaw.prepend k (M:=N) (N:=T) p t a
      (atStage k (M:=M) (N:=N) (p+1) f (GenericRaw.pack k M (p+1) w x))
  rw [CofaceNaturality.atStage_pack]
  rw [GenericRaw.pack_succ, GenericRaw.pack_succ, GenericRaw.prepend_pure, GenericRaw.prepend_pure]
  simp only [LinearMap.comp_apply, CofaceNaturality.atStage_pack]

theorem pre_transition (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    pre k (A:=A) (B:=B) (C:=C) f q (t+1) (transitionStage k (A:=B) (B:=C) q t a) =
      transitionStage k (A:=A) (B:=C) q t (pre k (A:=A) (B:=B) (C:=C) f q t a) := by
  funext p i
  cases p with
  | zero => simp only [pre, transitionStage, LinearMap.zero_comp]
  | succ p =>
    simp only [pre, transitionStage, prepend_pre, LinearMap.smul_comp, LinearMap.comp_assoc]

#print axioms pre_transition
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPreStage
end
