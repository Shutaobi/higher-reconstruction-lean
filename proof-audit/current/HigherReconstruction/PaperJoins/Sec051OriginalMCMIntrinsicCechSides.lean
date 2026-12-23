import HigherReconstruction.PaperJoins.Sec051OriginalMCMCechCentralizerTransport

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian cechKModule51
universe u

section Reading
variable {k R M A D : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring A] [Algebra k A] [Ring D] [Algebra k D] [Algebra (O k) D]
    [IsScalarTower k (O k) D]
    (P : Parameter k A D) (Q : Parameter k (Stable R M) D)
    (β : Stable R M ≃ₐ[k] A)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) Q)
    (mark : ∀ d, P.q (β d) = Q.q d)

include mark in
theorem originalIntrinsicCoefficientSides51 :
    let j : Omega k D ≃ₗ[k] originalCechOmega51 k R (Stable R M) l.t :=
      omegaOnUnreducedCech51 AlgEquiv.refl Q l
    (∀ a w, j (P.actions.left a w) =
      cechDualAct51 k R (Stable R M) l.t (LinearMap.mulRight R (β.symm a)) (j w)) ∧
    (∀ a w, j (P.actions.right w a) =
      cechDualAct51 k R (Stable R M) l.t (LinearMap.mulLeft R (β.symm a)) (j w)) := by
  let j : Omega k D ≃ₗ[k] originalCechOmega51 k R (Stable R M) l.t :=
    omegaOnUnreducedCech51 AlgEquiv.refl Q l
  have m (a : A) : P.q a = Q.q (β.symm a) :=
    (congrArg P.q (β.apply_symm_apply a)).symm.trans (mark (β.symm a))
  constructor
  · intro a w
    apply LinearMap.ext
    intro y
    change j (Omega.left (P.q a) w) y =
      j w (Loc.onH l.t (Stable R M) (LinearMap.mulRight R (β.symm a)) y)
    rw [m a]
    let d := β.symm a
    have b := omegaOnUnreducedCech_both51 AlgEquiv.refl Q l d 1 w y
    change j (Omega.right (Q.q 1) (Omega.left (Q.q d) w)) y =
      j w (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R (1 : Stable R M)).comp
        (LinearMap.mulRight R d)) y) at b
    have h : (LinearMap.mulLeft R (1 : Stable R M)).comp (LinearMap.mulRight R d) =
        LinearMap.mulRight R d := LinearMap.ext fun v => one_mul (v*d)
    rw [map_one Q.q,Omega.right_one,h] at b
    exact b
  · intro a w
    apply LinearMap.ext
    intro y
    change j (Omega.right (P.q a) w) y =
      j w (Loc.onH l.t (Stable R M) (LinearMap.mulLeft R (β.symm a)) y)
    rw [m a]
    let d := β.symm a
    have b := omegaOnUnreducedCech_both51 AlgEquiv.refl Q l 1 d w y
    change j (Omega.right (Q.q d) (Omega.left (Q.q 1) w)) y =
      j w (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R d).comp
        (LinearMap.mulRight R (1 : Stable R M))) y) at b
    have h : (LinearMap.mulLeft R d).comp (LinearMap.mulRight R (1 : Stable R M)) =
        LinearMap.mulLeft R d := LinearMap.ext fun v => congrArg (fun e => d*e) (mul_one v)
    rw [map_one Q.q,Omega.left_one,h] at b
    exact b
end Reading

private theorem reindexUnitWitness51 {C C' : Type u} [Monoid C] [Monoid C']
    (h : C ≃* C') (p : C' → Prop)
    (hex : ∃! c : C'ˣ, p (c : C')) :
    ∃! d : Cˣ, p (h (d : C)) := by
  obtain ⟨c,hc,hu⟩ := hex
  let down : C'ˣ →* Cˣ := Units.map h.symm.toMonoidHom
  let up : Cˣ →* C'ˣ := Units.map h.toMonoidHom
  refine ⟨down c,?_,?_⟩
  · exact (congrArg p (h.apply_symm_apply (c : C'))).mpr hc
  · intro d hd
    have he : up d = c := hu (up d) hd
    apply Units.ext
    apply h.injective
    exact (congrArg (fun x : C'ˣ => (x : C')) he).trans
      (h.apply_symm_apply (c : C')).symm

section Normalization
variable {k Λ D V : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring D] [Algebra k D]
    [AddCommGroup V] [Module k V] (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (g : Represents W P) (j : Omega k P.R ≃ₗ[k] V) (red : D ≃ₐ[k] P.R)
    (L T : W.words.fragment.H0 → Module.End k V)
    (hl : ∀ a w, j (P.chart.actions.left a w) = L a (j w))
    (hr : ∀ a w, j (P.chart.actions.right w a) = T a (j w))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6200 in
include hl hr in
theorem originalIntrinsicNormalization51 (e : COS.H (full W) (-1) ≃ₗ[k] V)
    (ol : ∀ a x, e (multiply ((fullH0 W).symm a) x rfl) = L a (e x))
    (orr : ∀ x a, e (multiply x ((fullH0 W).symm a) rfl) = T a (e x)) :
    ∃! c : (Subring.center D)ˣ, ∀ x, e x =
      j ((Subring.centerCongr red.toRingEquiv (c : Subring.center D)) • g.e x) := by
  let alt : Represents W P := {
    e := e.trans j.symm
    left := by
      intro a x
      apply j.injective
      exact (j.apply_symm_apply _).trans ((ol a x).trans
        ((congrArg (L a) (j.apply_symm_apply (e x))).symm.trans (hl a _).symm))
    right := by
      intro x a
      apply j.injective
      exact (j.apply_symm_apply _).trans ((orr x a).trans
        ((congrArg (T a) (j.apply_symm_apply (e x))).symm.trans (hr a _).symm)) }
  let p (c : Subring.center P.R) : Prop := ∀ x : COS.H (full W) (-1), e x = j (c • g.e x)
  have hx : ∃! c : (Subring.center P.R)ˣ, p (c : Subring.center P.R) := by
    obtain ⟨c,hc,hu⟩ := g.unit alt
    refine ⟨c,?_,?_⟩
    · intro x
      exact (j.apply_symm_apply (e x)).symm.trans (congrArg (fun y : Omega k P.R => j y) (hc x))
    · intro d hd
      apply hu
      intro x
      apply j.injective
      exact (j.apply_symm_apply (e x)).trans (hd x)
  exact reindexUnitWitness51 (Subring.centerCongr red.toRingEquiv).toMulEquiv p hx
end Normalization

#print axioms originalIntrinsicCoefficientSides51
#print axioms originalIntrinsicNormalization51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
