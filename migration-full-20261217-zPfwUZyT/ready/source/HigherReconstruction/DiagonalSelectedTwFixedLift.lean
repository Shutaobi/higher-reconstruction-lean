import HigherReconstruction.DiagonalBRTVResidue
import HigherReconstruction.DiagonalSelectedTwNearIdentity
import HigherReconstruction.PeifferCountNatural
import HigherReconstruction.PeifferContactRoot
/-!
# Lifting a fixed isomorphism of two minimal formal hypersurface presentations
Both maps are written over the same quotient R, by choosing the
second fibre using the given isomorphism. In particular the eventual
ambient automorphism lifts exactly that isomorphism, not another one.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient
open DiagonalMixed MvPowerSeries FormalDiagonalHessian IsLocalRing
open BRTV ContactDescent.Small ContactFormal.Series
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] [Fintype J] {F : P k I} {G : P k J}
  (s : Fibre k R F) (t : Fibre k R G)
  (h : F ∈ maximalIdeal (P k I)^2) (g : G ∈ maximalIdeal (P k J)^2)
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

omit [Fintype J] in
include h in
theorem agree (a : P k I →ₐ[k] R) (ha : ∀ i, a (X i) = s.π (X i)) (x : P k I) :
    a x = s.π x := by
  letI := s.locality h
  letI := s.noetherian
  have ind (n : ℕ) (y : P k I) : a y - s.π y ∈ maximalIdeal R^n := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      obtain ⟨b,hb⟩ := exists_splitting (y - C (constantCoeff y)) (by simp)
      have e : a y - s.π y = ∑ i, s.π (X i) * (a (b i) - s.π (b i)) := by
        calc
          _ = a (y-C (constantCoeff y)) - s.π (y-C (constantCoeff y)) := by
            have ca : a (C (constantCoeff y)) = algebraMap k R (constantCoeff y) := a.commutes _
            have cs : s.π (C (constantCoeff y)) = algebraMap k R (constantCoeff y) := s.π.commutes _
            rw [map_sub,map_sub,ca,cs]
            abel
          _ = _ := by
            unfold Splits at hb
            rw [← hb]
            simp only [map_sum,map_mul,ha,mul_sub,Finset.sum_sub_distrib]
      rw [e,pow_succ']
      apply Ideal.sum_mem
      intro i _
      refine Ideal.mul_mem_mul ?_ (ih _)
      change ¬ IsUnit _
      rw [s.isUnit h,s.residue_eval h,constantCoeff_X]
      exact not_not.mpr rfl
  apply sub_eq_zero.mp
  change a x - s.π x ∈ (⊥ : Ideal R)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top']
  exact Ideal.mem_iInf.mpr fun n => ind n x

omit [Fintype J] in
include h g in
theorem exists_lift :
    ∃ a : P k I →ₐ[k] P k J, ∀ x, t.π (a x) = s.π x := by
  choose v hv using fun i : I => t.onto (s.π (X i))
  have hv' : HasSubst v := by
    constructor
    · intro i
      have z : ¬ IsUnit (t.π (v i)) := by
        rw [hv,s.isUnit h,s.residue_eval h,constantCoeff_X]
        exact not_not.mpr rfl
      rw [t.isUnit g,t.residue_eval g,not_ne_iff] at z
      exact ⟨1,by rw [pow_one,z]⟩
    · intro d
      exact Set.toFinite _
  let a := substAlgHom (R:=k) hv'
  refine ⟨a,agree s h (t.π.comp a) ?_⟩
  intro i
  rw [AlgHom.comp_apply,show a (X i) = v i from substAlgHom_X _ _,hv]

include h in
theorem exact_identity (a : P k I →ₐ[k] P k I)
    (q : ∀ x, s.π (a x) = s.π x) : Function.Bijective a := by
  classical
  letI : IsAdicComplete (maximalIdeal (P k I)) (P k I) := by
    rw [variables_eq]
    exact coordinate_adic_complete
  apply reversible (maximalIdeal (P k I))
  intro x
  have m : x - a x ∈ Ideal.span {F} := by
    rw [← s.eq_zero,map_sub,q,sub_self]
  exact (Ideal.span_singleton_le_iff_mem _).mpr h m

include h g in
theorem lift_equiv :
    ∃ e : P k I ≃ₐ[k] P k J, ∀ x, t.π (e x) = s.π x := by
  obtain ⟨a,ha⟩ := exists_lift s t h g
  obtain ⟨b,hb⟩ := exists_lift t s g h
  have sa := exact_identity s h (b.comp a) (fun x => (hb _).trans (ha x))
  have sb := exact_identity t g (a.comp b) (fun y => (ha _).trans (hb y))
  have ok : Function.Bijective a := by
    constructor
    · intro x y eq
      exact sa.1 (congrArg b eq)
    · intro y
      obtain ⟨x,r⟩ := sb.2 y
      exact ⟨b x,r⟩
  exact ⟨AlgEquiv.ofBijective a ok,ha⟩

#print axioms agree
#print axioms exists_lift
#print axioms exact_identity
#print axioms lift_equiv
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient
end
