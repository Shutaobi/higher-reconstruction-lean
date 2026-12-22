import HigherReconstruction.DiagonalBRTVExactGammaResolutionVanishing31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31

/-! Apply the actual high Tate resolution to the given exact Γ image.
The actual finite augmentation and the actual differential ranges
compute the original Γ image of ker(comparison); no qPerf-to-S
transport or inverse from a different model is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery PointRecovery.Morita DiagonalRight
open MvPowerSeries DiagonalOrdinary DiagonalMixed
open HigherReconstruction.Periodic BoundedCoh BoundedQuotient SYStalk.StalkBounded
open FiniteQuotient DiagonalTower
universe u v
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
variable {O : Type v} {C : Cat.{u} O}
variable {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], O}
variable (J : ExactImage R C Γ) (sh : C.Shifts) (co : C.Cones) (hR : C.IsZero (Γ R))
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

include J sh co hR in
theorem selectedHighActualGammaKernel_zero31 (hF : F ≠ 0) :
    C.IsZero (@Γ (LinearMap.ker (s.comparison h hb)) _ _
      (selectedComparisonKernelFinite31 k s h hb)) := by
  let P := pointHighTailComplex31 s hb
  let hFin := selectedComparisonKernelFinite31 k s h hb
  letI : Module.Finite R (LinearMap.ker (s.comparison h hb)) := hFin
  letI : ∀ n : ℤ, Module.Finite R (P.cochain.X n) := P.finiteTerm
  let V := ordinaryKernelCoh31 (s.comparison h hb) hFin
  let Q := SYStalk.StalkBounded.object V
  have hLow := pointLowTateExactNegative31_actual s hb hF
  have hQ : Quasi (selectedHighKernelChain31 s h hb hFin) :=
    selectedHighKernelChain31_quasi_of_low s h hb hFin hLow hF
  have hExact (n : ℤ) (hn : n+1<0) (x : P.cochain.X (n+1))
      (hx : P.cochain.d (n+1) x = 0) :
      ∃ y : P.cochain.X n, P.cochain.d n y = x := by
    letI : Subsingleton (Q.cochain.X (n+1)) :=
      SYStalk.StalkComplex.nonzero_degree_trivial V (n+1) (by omega)
    exact hQ.detect n x hx ⟨0,Subsingleton.elim _ _⟩
  have hTerm (n : ℤ) : C.IsZero (Γ (P.cochain.X n)) := by
    letI : Module.Projective R (P.cochain.X n) := pointHighTailComplex31_projective s hb n
    exact J.originalGamma_finiteProjective_zero31 sh co hR (P.cochain.X n)
  have hAug (x : P.cochain.X 0) :
      selectedHighKernelAug31 s h hb x = 0 ↔
        ∃ y : P.cochain.X (-1), P.cochain.d (-1) y = x := by
    constructor
    · exact selectedHighKernelAug31_detect s h hb hLow x
    · rintro ⟨y,rfl⟩
      exact selectedHighKernelAug31_d s h hb y
  exact J.originalGamma_zero_of_augmentedResolution31 P.cochain P.lower
    (fun i hi => P.outside i (Or.inl hi)) hExact hTerm (selectedHighKernelAug31 s h hb)
    (selectedHighKernelAug31_onto s h hb) hAug

include sh co hR in
theorem selectedHighActualGammaArrow_iso31 (hF : F ≠ 0) :
    ∃ e : C.Iso (Γ (s.cokernel (point hb)).M) (Γ (Coh.residue R).M) 0,
      e.hom = J.map (s.comparison h hb) := by
  letI : Module.Finite R (LinearMap.ker (s.comparison h hb)) :=
    selectedComparisonKernelFinite31 k s h hb
  exact J.originalGamma_surjIso_of_kernel_zero31 (s.comparison h hb) (s.comparison_onto h hb)
    (selectedHighActualGammaKernel_zero31 s h hb J sh co hR hF)

#print axioms selectedHighActualGammaKernel_zero31
#print axioms selectedHighActualGammaArrow_iso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
