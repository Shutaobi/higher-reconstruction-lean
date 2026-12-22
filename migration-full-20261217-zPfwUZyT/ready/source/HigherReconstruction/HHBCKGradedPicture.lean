import HigherReconstruction.HHBCKCoeffImage
import HigherReconstruction.HHBCKNoAR

/-! §5.3, lines 2315–18. The actual H⁻¹ is the balanced-word kernel B,
and the even and odd identifications are left A-linear. The finite
coefficient ring is the exact central image, not a replacement for A. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm ResidueDual
universe u
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 120000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (a : NCCR.Transfer (presentation W))
  (s : (balanced W).Choice)

def kernelLeft : Module W.words.fragment.H0 (LinearMap.ker (balanced W).bd) where
  smul x m := (Kernel.actions s).L x m
  one_smul := (Kernel.actions s).L_one
  mul_smul := (Kernel.actions s).L_mul
  smul_zero x := ((Kernel.actions s).L x).map_zero
  smul_add x m n := ((Kernel.actions s).L x).map_add m n
  zero_smul m := LinearMap.congr_fun (Kernel.actions s).L.map_zero m
  add_smul x y m := LinearMap.congr_fun ((Kernel.actions s).L.map_add x y) m

def kernelAtMinus :
    letI := kernelLeft W s
    (LinearMap.ker (balanced W).bd) ≃ₗ[W.words.fragment.H0] a.pres.Graded (-1) := by
  letI := kernelLeft W s
  let e : (LinearMap.ker (balanced W).bd) →ₗ[W.words.fragment.H0] a.pres.Graded (-1) :=
    { toFun := beta W
      map_add' := (beta W).map_add
      map_smul' := beta_left W a.pres s }
  exact LinearEquiv.ofBijective e (beta W).bijective

variable {L : AlgebraDG k} (b : Booth (Adjoined.full W) L) (uL : PeriodUnit L (-2))

include b uL in
theorem parity_over_hzero (i : ℤ) (hi : i ≤ 0) :
    letI := kernelLeft W s
    (i % 2 = 0 → Nonempty (W.words.fragment.H0 ≃ₗ[W.words.fragment.H0] a.pres.Graded i)) ∧
    (i % 2 ≠ 0 → Nonempty ((LinearMap.ker (balanced W).bd) ≃ₗ[W.words.fragment.H0] a.pres.Graded i)) := by
  letI := kernelLeft W s
  refine ⟨NCCR.even a.pres (compare W b) uL hi,?_⟩
  intro odd
  obtain ⟨f⟩ := NCCR.odd a.pres (compare W b) uL hi odd
  exact ⟨(kernelAtMinus W a s).trans f⟩

variable (T : Type u) [CommRing T] [Algebra T Λ]
  [IsNoetherianRing T] [Module.Finite T Λ]

include b uL in
theorem finite_over_image (i : ℤ) (hi : i ≤ 0) :
    letI := Module.compHom (a.pres.Graded i) (CoeffImage.embed T W.words.fragment.H0)
    Module.Finite (CoeffImage.Base T W.words.fragment.H0) (a.pres.Graded i) := by
  letI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  letI := NCCR.finite a.pres (compare W b) uL (minus_finite_direct W T a.pres) i hi
  exact CoeffImage.scalar_finite T W.words.fragment.H0 (a.pres.Graded i)

#print axioms kernelLeft
#print axioms kernelAtMinus
#print axioms parity_over_hzero
#print axioms finite_over_image
end HigherReconstruction.PeifferBar.Adjoined
end
