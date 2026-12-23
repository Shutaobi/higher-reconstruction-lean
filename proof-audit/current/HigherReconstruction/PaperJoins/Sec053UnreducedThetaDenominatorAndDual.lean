import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCechToAlgebraicOmega
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCentreRadicalParameter
import HigherReconstruction.PeifferOrbitMarked

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC

open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame ResidueDual IsLocalRing
universe u
section Cofinal
variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Powers are compared in the original centre, before quotienting by finite
length elements. Neither regularity of t nor cancellation is used. -/
theorem originalCentreClearGivenTheta53 (θ : A ≃ₐ[k] B)
    (t : Subring.center A) (s : Subring.center B)
    (ht : (Ideal.span ({t} : Set (Subring.center A))).radical =
      (⊥ : Ideal (Subring.center A)).jacobson)
    (hs : s ∈ (⊥ : Ideal (Subring.center B)).jacobson) :
    ∃ (m : ℕ) (c : Subring.center B),
      (s : B)^m = θ (t : A) * (c : B) := by
  let α := Subring.centerCongr θ.toRingEquiv
  let β := Subring.centerCongr θ.symm.toRingEquiv
  have hs' : β s ∈ (⊥ : Ideal (Subring.center A)).jacobson := by
    rw [← FixedPhi.Ordinary.centre_radical θ.symm]
    exact Ideal.mem_map_of_mem β.toRingHom hs
  rw [← ht] at hs'
  obtain ⟨m,hm⟩ := hs'
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨m,α d,?_⟩
  have hv : (θ.symm (s : B))^m = (t : A) * (d : A) :=
    congrArg (fun v : Subring.center A => (v : A)) hd
  have h := congrArg θ hv
  simpa only [map_pow,map_mul,AlgEquiv.apply_symm_apply] using h
end Cofinal

section Geometry
variable {k R S M N : Type u} [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [AddCommGroup N]
    [Module S N] [Module k N] [IsScalarTower k S N]
    {D E : Type u} [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)]
    (F : Parameter k (Stable R M) D) (G : Parameter k (Stable S N) E)
    (θ : Stable R M ≃ₐ[k] Stable S N)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
    (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)

def originalUnreducedThetaLoc53 :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    letI := Module.compHom (Loc.H r.t (Stable S N)) (algebraMap k S)
    Loc.H l.t (Stable R M) ≃ₗ[k] Loc.H r.t (Stable S N) :=
  ((unreducedCechToPrincipal51 AlgEquiv.refl F l).trans (F.intrinsic G θ).loc).trans
    (unreducedCechToPrincipal51 AlgEquiv.refl G r).symm

set_option maxHeartbeats 850000 in
/-- Literal readout of the functorial division by the *new* denominator, on
the original, possibly torsion numerator. The clearing element need not be a unit. -/
theorem originalUnreducedTheta_layer53 (m : ℕ) (c : Subring.center (Stable S N))
    (clear : (algebraMap S (Stable S N) r.t)^m =
      θ (algebraMap R (Stable R M) l.t) * (c : Stable S N)) (n : ℕ) (x : Stable R M) :
    originalUnreducedThetaLoc53 F G θ l r (Loc.layer l.t (Stable R M) n x) =
      Loc.layer r.t (Stable S N) (m*n) ((c : Stable S N)^n * θ x) := by
  let e := unreducedCechToPrincipal51 AlgEquiv.refl G r
  let d := unreducedCechToPrincipal51 AlgEquiv.refl F l
  let t := F.intrinsic G θ
  have hl : F.q (algebraMap R (Stable R M) l.t) = Parameter.parameter k D := l.marked
  have hr : G.q (algebraMap S (Stable S N) r.t) = Parameter.parameter k E := r.marked
  let p : Parameter.Step (F.bar G θ) := {
    n := m
    z := G.q c
    eq := by
      calc
        (Parameter.parameter k E)^m = G.q ((algebraMap S (Stable S N) r.t)^m) := by rw [map_pow,hr]
        _ = G.q (θ (algebraMap R (Stable R M) l.t) * (c : Stable S N)) := congrArg G.q clear
        _ = _ := by rw [map_mul,←hl,F.bar_q] }
  apply e.injective
  change e (e.symm (t.loc (d (Loc.layer l.t (Stable R M) n x)))) = _
  rw [e.apply_symm_apply]
  change (F.intrinsic G θ).loc
    (unreducedCechToPrincipal51 AlgEquiv.refl F l (Loc.layer l.t (Stable R M) n x)) =
    unreducedCechToPrincipal51 AlgEquiv.refl G r
      (Loc.layer r.t (Stable S N) (m*n) ((c : Stable S N)^n * θ x))
  rw [unreducedCechToPrincipal_fraction51,unreducedCechToPrincipal_fraction51,
    F.intrinsic_step G θ rfl p,p.push_slot]
  change Parameter.slot (k:=k) (m*n) (G.q (c : Stable S N)^n * F.bar G θ (F.q x)) =
    Parameter.slot (k:=k) (m*n) (G.q ((c : Stable S N)^n * θ x))
  apply congrArg (fun y : E => Parameter.slot (k:=k) (m*n) y)
  rw [F.bar_q G θ x, map_mul G.q, map_pow G.q]

/-- No pointwise equality between arbitrary local-duality calibrations is
asserted: this equality concerns the *intrinsic* chart coefficient itself. -/
theorem originalUnreducedTheta_dual53 (w : Omega k D) (v : Loc.H l.t (Stable R M)) :
    omegaOnUnreducedCech51 AlgEquiv.refl G r ((F.intrinsic G θ).dual w)
      (originalUnreducedThetaLoc53 F G θ l r v) =
    omegaOnUnreducedCech51 AlgEquiv.refl F l w v := by
  let e := unreducedCechToPrincipal51 AlgEquiv.refl G r
  let d := unreducedCechToPrincipal51 AlgEquiv.refl F l
  let t := F.intrinsic G θ
  change Omega.unwrap (t.dual w) (e (e.symm (t.loc (d v)))) = Omega.unwrap w (d v)
  rw [e.apply_symm_apply]
  exact t.dual_apply w (d v)


set_option maxHeartbeats 850000 in
/-- Both radical equalities below have the exact type returned, independently
on each original MCM side, by originalMCMUnreducedCentreSupport51. The
same c and m work for all n, all numerators, and both module actions. -/
theorem originalUnreducedThetaCofinalAndSandwich53
    (hA : (Ideal.span ({algebraMap R (Subalgebra.center R (Stable R M)) l.t} :
        Set (Subalgebra.center R (Stable R M)))).radical =
        (⊥ : Ideal (Subalgebra.center R (Stable R M))).jacobson)
    (hB : (Ideal.span ({algebraMap S (Subalgebra.center S (Stable S N)) r.t} :
        Set (Subalgebra.center S (Stable S N)))).radical =
        (⊥ : Ideal (Subalgebra.center S (Stable S N))).jacobson) :
    ∃ (m : ℕ) (c : Subring.center (Stable S N)),
      (algebraMap S (Stable S N) r.t)^m = θ (algebraMap R (Stable R M) l.t) * (c : Stable S N) ∧
      (∀ n x, originalUnreducedThetaLoc53 F G θ l r (Loc.layer l.t (Stable R M) n x) =
        Loc.layer r.t (Stable S N) (m*n) ((c : Stable S N)^n * θ x)) ∧
      ∀ a b z, originalUnreducedThetaLoc53 F G θ l r
        (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) z) =
        Loc.onH r.t (Stable S N) ((LinearMap.mulLeft S (θ b)).comp (LinearMap.mulRight S (θ a)))
          (originalUnreducedThetaLoc53 F G θ l r z) := by
  let t : Subring.center (Stable R M) := algebraMap R (Subalgebra.center R (Stable R M)) l.t
  let s : Subring.center (Stable S N) := algebraMap S (Subalgebra.center S (Stable S N)) r.t
  have ht : (Ideal.span ({t} : Set (Subring.center (Stable R M)))).radical =
      (⊥ : Ideal (Subring.center (Stable R M))).jacobson := hA
  have hs : s ∈ (⊥ : Ideal (Subring.center (Stable S N))).jacobson := by
    change algebraMap S (Subalgebra.center S (Stable S N)) r.t ∈
      (⊥ : Ideal (Subalgebra.center S (Stable S N))).jacobson
    rw [← hB]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨m,c,hc⟩ := originalCentreClearGivenTheta53 θ t s ht hs
  have clear : (algebraMap S (Stable S N) r.t)^m =
      θ (algebraMap R (Stable R M) l.t) * (c : Stable S N) := hc
  have slot := originalUnreducedTheta_layer53 F G θ l r m c clear
  refine ⟨m,c,clear,slot,?_⟩
  intro a b z
  obtain ⟨n,x,rfl⟩ := Loc.rep l.t (Stable R M) z
  rw [Loc.onH_layer,slot n (((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) x),
    slot n x,Loc.onH_layer]
  apply congrArg (Loc.layer r.t (Stable S N) (m*n))
  change (c : Stable S N)^n * θ (b*(x*a)) = θ b * (((c : Stable S N)^n * θ x)*θ a)
  have comm : Commute (c : Stable S N) (θ b) := ((Subring.mem_center_iff.mp c.property) _).symm
  simp only [map_mul]
  calc
    _ = ((c : Stable S N)^n * θ b) * (θ x * θ a) := (mul_assoc _ _ _).symm
    _ = (θ b * (c : Stable S N)^n) * (θ x * θ a) :=
      congrArg (fun v : Stable S N => v * (θ x * θ a)) (comm.pow_left n).eq
    _ = _ := by simp only [mul_assoc]

#print axioms originalUnreducedThetaCofinalAndSandwich53

#print axioms originalCentreClearGivenTheta53
#print axioms originalUnreducedTheta_layer53
#print axioms originalUnreducedTheta_dual53
end Geometry
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC
end
