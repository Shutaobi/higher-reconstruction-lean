import HigherReconstruction.PaperJoins.Sec053FixedPhiOriginalTernaries
import HigherReconstruction.PaperJoins.Sec053UnreducedThetaDenominatorAndDual

/-! The prescribed map on the two original ordinary algebras, with the full algebraic
unreduced Cech dual as the actual ordinary Hochschild coefficient at both ends. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

open CechSupport CechSupport.Lift.OriginalReductionPC

section ActualCechPhi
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

set_option maxHeartbeats 900000 in
/-- Conjugation on the two concrete Hochschild coefficient spaces is the
ordinary algebraic dual of the inverse localization map.  This holds on every
raw cochain, every word (including []), and every target test, not just on a
preferred generator of K. -/
theorem originalCechThetaOnEveryRawWord53 :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    letI := Module.compHom (Loc.H r.t (Stable S N)) (algebraMap k S)
    let jA := omegaOnUnreducedCech51 AlgEquiv.refl F l
    let jB := omegaOnUnreducedCech51 AlgEquiv.refl G r
    let e := CechSupport.Lift.OriginalReductionPC.originalUnreducedThetaLoc53 F G θ l r
    ∀ (f : List (Stable R M) → (Loc.H l.t (Stable R M) →ₗ[k] k)) (w : List (Stable S N)),
      jB (FixedPhi.Ordinary.push (F.intrinsic G θ).change (fun xs => jA.symm (f xs)) w) =
        (f (w.map θ.symm)).comp e.symm.toLinearMap := by
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  letI := Module.compHom (Loc.H r.t (Stable S N)) (algebraMap k S)
  let jA := omegaOnUnreducedCech51 AlgEquiv.refl F l
  let jB := omegaOnUnreducedCech51 AlgEquiv.refl G r
  let e := CechSupport.Lift.OriginalReductionPC.originalUnreducedThetaLoc53 F G θ l r
  change ∀ (f : List (Stable R M) → (Loc.H l.t (Stable R M) →ₗ[k] k))
      (w : List (Stable S N)),
    jB (FixedPhi.Ordinary.push (F.intrinsic G θ).change (fun xs => jA.symm (f xs)) w) =
      (f (w.map θ.symm)).comp e.symm.toLinearMap
  intro f w
  apply LinearMap.ext
  intro y
  let x := f (w.map θ.symm)
  have h := CechSupport.Lift.OriginalReductionPC.originalUnreducedTheta_dual53 F G θ l r (jA.symm x) (e.symm y)
  change jB ((F.intrinsic G θ).dual (jA.symm x)) (e (e.symm y)) = jA (jA.symm x) (e.symm y) at h
  rw [e.apply_symm_apply, jA.apply_symm_apply] at h
  exact h

#print axioms originalCechThetaOnEveryRawWord53
end ActualCechPhi
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end