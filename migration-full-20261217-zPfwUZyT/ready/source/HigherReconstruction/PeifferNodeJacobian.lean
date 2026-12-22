import HigherReconstruction.PeifferPSParameters
import HigherReconstruction.PeifferMFSupport
import HigherReconstruction.PeifferNodePullPrime

/-! # Derivative annihilation for the actual partner of the node

Use the concrete hypersurface chart as the structure map. No choice of
singular subset and no geometric regularity or Jacobian criterion is needed.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Sing
open PowerSeries Residual IsLocalRing SeriesRing
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {k S G : Type u} [Field k] [CommRing S] [Algebra k S] {h : O k}
variable (b : S ≃ₐ[k] LocalModel h)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

def ambientHyp : letI := (drop b).toAlgebra; Hyp (Ambient k) S := by
  letI := (drop b).toAlgebra
  refine ⟨perturbed h,fun _ _ e => mul_left_cancel₀ (perturbed_ne h) e,drop_surj b,?_⟩
  intro x
  change x ∈ RingHom.ker (drop b) ↔ _
  rw [drop_kernel,ideal,Ideal.mem_span_singleton]
  exact ⟨fun ⟨y,e⟩ => ⟨y,e.symm⟩,fun ⟨y,e⟩ => ⟨y,e.symm⟩⟩

variable [IsLocalRing S] [AddCommGroup G] [Module k G] [Module S G] [IsScalarTower k S G]
  [Module.Finite S G] (c : Corner S G) (mcm : Depth.AtLeast S G 3)
attribute [local instance] Depth.local_series power_noetherian

include mcm in
theorem at_support (D : Diff (Ambient k)) :
    D.toAddMonoidHom (perturbed h) ∈ pre b (Series.supportIdeal S (c.A k)) := by
  letI := (drop b).toAlgebra
  letI : Module (Ambient k) G := Module.compHom G (algebraMap (Ambient k) S)
  letI : IsScalarTower (Ambient k) S G := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact jacobian_mcm k c (ambientHyp b) (Depth.parameters_four k) mcm D

variable [NeZero (2:k)]
include mcm in
theorem transverse_support {p : Ideal S} (hp : p.IsPrime)
    (r : Series.supportIdeal S (c.A k) ≤ p) :
    C X ∈ pre b p ∧ C (C X) ∈ pre b p ∧ X ∈ pre b p ∧ C (C (C h)) ∈ pre b p := by
  have z : (pre b p).IsPrime := hp.comap _
  have jac (D : Diff (Ambient k)) : D.toAddMonoidHom (perturbed h) ∈ pre b p :=
    r (at_support b c mcm D)
  have x := jac (dv k)
  have y := jac (du k)
  have w := jac (dw k)
  rw [v_perturbed] at x
  rw [u_perturbed] at y
  rw [w_perturbed] at w
  have v := (pre b p).neg_mem_iff.mp y
  have u := (pre b p).neg_mem_iff.mp x
  have a : X ∈ pre b p := by
    refine (z.mem_or_mem w).resolve_left ?_
    have t := (isUnit_iff_ne_zero.mpr (NeZero.ne (2:k))).map (algebraMap k (Ambient k))
    rw [map_ofNat] at t
    exact fun hh => z.ne_top ((pre b p).eq_top_of_isUnit_mem hh t)
  refine ⟨u,v,a,?_⟩
  have eq := pre_eqn b p
  change F k + C (C (C h)) ∈ pre b p at eq
  rw [formula] at eq
  exact ((pre b p).add_mem_iff_right ((pre b p).sub_mem
    ((pre b p).mul_mem_right _ a) ((pre b p).mul_mem_right _ u))).mp eq

variable [IsNoetherianRing S]
include b mcm in
theorem residual_support (θ : c.A k ≃ₐ[k] O k)
    (res : Function.Surjective (algebraMap k (S ⧸ maximalIdeal S))) : h = 0 := by
  haveI := c.finite k
  haveI := c.tower k
  have hp := Puncture.prime (T:=S) θ
  have lt := pre_lt b (Puncture.punctured θ res)
  obtain ⟨u,v,w,m⟩ := transverse_support b c mcm hp le_rfl
  by_contra ne
  exact lt.not_ge (origin_only ((inferInstance : (maximalIdeal S).IsPrime).comap _)
    u v w (parameter_mem (hp.comap _) ne m))

#print axioms ambientHyp
#print axioms at_support
#print axioms transverse_support
#print axioms residual_support
end HigherReconstruction.ResidueDual.Node.Sing

