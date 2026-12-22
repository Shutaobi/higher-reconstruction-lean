import HigherReconstruction.DiagonalBRTVCWOmegaProjectiveLargeVanish31
import HigherReconstruction.DiagonalBRTVCWStalkPreHZeroOfKernelVanish31
import HigherReconstruction.DiagonalBRTVSYStalkKernelFiniteResolution31

/-! Apply the fixed-stage calculation to the actual literal kernel
resolution, and hence to the original precomposition map. The single
external comparison here is Chen--Wang, Proposition 7.3 / Remark 7.4(1)
on the precise resolution arrow, with E=k, Λ=R and target Ω_nc^t(T).
The target can be infinitely generated over R, so Corollary 7.5 alone
would not cover the application. No H⁰ comparison is assumed directly. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31

open DiagonalTower (Quasi Chain)
open DiagonalClasses (H onH onH_bij)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularPreStage (preChain)
open StalkBounded (object ordinaryKernelCoh31 ordinaryKernelFiniteResolution31)
open OmegaArityStrip31 (projective_omega_large_H31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T : Coh R}
variable (f : M.M →ₗ[R] N.M) (hFin : Module.Finite R (LinearMap.ker f))

def CW73KernelPreInput31 (T : Coh R) : Prop :=
  ∀ (P : BoundedCoh R) (a : Chain P.cochain (object (ordinaryKernelCoh31 f hFin)).cochain),
    Quasi a → ∀ t : ℕ,
      Quasi (preChain k (A:=P) (B:=object (ordinaryKernelCoh31 f hFin)) (C:=object T) a t)

theorem stalkPreOnH_hZero_eventual31 (hf : Function.Surjective f)
    (hRes : ordinaryKernelFiniteResolution31 f hFin)
    (hCW : CW73KernelPreInput31 k f hFin T) :
    ∃ m : ℕ, ∀ t ≥ m, Function.Bijective (onH (stalkPreChain31 k (T:=T) f t) 0) := by
  obtain ⟨P,hP,a,ha⟩ := hRes
  let m : ℕ := (2-P.lower).toNat
  refine ⟨m, ?_⟩
  intro t ht
  have hl : -(t : ℤ) + 1 < P.lower := by
    dsimp only [m] at ht
    omega
  let K₀ := object (ordinaryKernelCoh31 f hFin)
  let F := preChain k (A:=P) (B:=K₀) (C:=object T) a t
  have hF : Quasi F := hCW P a ha t
  have hs (q : ℤ) (h : -(t : ℤ)-(q+1) < P.lower) :
      Subsingleton (H (stageComplex k K₀ (object T) t) (q+1)) := by
    letI : Subsingleton (H (stageComplex k P (object T) t) (q+1)) :=
      projective_omega_large_H31 k P T q t hP h
    constructor
    intro x y
    exact (onH_bij F hF (q+1)).injective (Subsingleton.elim _ _)
  exact stalkPreOnH_hZero_bij_of_kernel_vanish31 k f hFin hf t (hs (-2) (by omega)) (hs (-1) (by omega))

#print axioms CW73KernelPreInput31
#print axioms stalkPreOnH_hZero_eventual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
