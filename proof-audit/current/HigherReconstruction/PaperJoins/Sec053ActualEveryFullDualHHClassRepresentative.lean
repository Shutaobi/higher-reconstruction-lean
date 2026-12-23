import HigherReconstruction.PaperJoins.Sec053FixedPhiOriginalUnreducedCechTernaries
import HigherReconstruction.PaperJoins.Sec053ActualOrdinaryFullDualChangeOnAllUnreducedCochains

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

set_option maxHeartbeats 1000000 in
/-- Every class on the unreduced full dual has a source representative for which the
map on the actual quotient is read on every word by inverse localization, in every
degree. This is the conjugated map used by the fixed-φ terminal. -/
theorem originalCechThetaRepresentative53 (n : ℤ) :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    letI := Module.compHom (Loc.H r.t (Stable S N)) (algebraMap k S)
    let ja := omegaOnUnreducedCech51 AlgEquiv.refl F l
    let jb := omegaOnUnreducedCech51 AlgEquiv.refl G r
    let e := originalUnreducedThetaLoc53 F G θ l r
    let ia := originalCechHHMark53 F l n
    let ib := originalCechHHMark53 G r n
    ∀ u, ∃ c : FixedPhi.Ordinary.cycles F.actions n,
      ia (FixedPhi.Ordinary.classOf F.actions n c) = u ∧
      let g := FixedPhi.Ordinary.pushCycle (F.intrinsic G θ).change n c
      (((ia.symm.trans (F.phiStar G θ n)).trans ib) u =
        ib (FixedPhi.Ordinary.classOf G.actions n g)) ∧
      ∀ w, jb (g.val w) = (ja (c.val (w.map θ.symm))).comp e.symm.toLinearMap := by
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  letI := Module.compHom (Loc.H r.t (Stable S N)) (algebraMap k S)
  let ja := omegaOnUnreducedCech51 AlgEquiv.refl F l
  let jb := omegaOnUnreducedCech51 AlgEquiv.refl G r
  let e := originalUnreducedThetaLoc53 F G θ l r
  let ia := originalCechHHMark53 F l n
  let ib := originalCechHHMark53 G r n
  letI := FullDualHH.centreRead53 (Subring.center D) ja
  letI := FullDualHH.centreComm53 (Subring.center D) ja
  letI := FullDualHH.centreRead53 (Subring.center E) jb
  letI := FullDualHH.centreComm53 (Subring.center E) jb
  change ∀ (u : FixedPhi.Ordinary.HH (FullDualHH.actionsRead53 F.actions ja) n),
      ∃ c : FixedPhi.Ordinary.cycles F.actions n,
        ia (FixedPhi.Ordinary.classOf F.actions n c) = u ∧
        let g := FixedPhi.Ordinary.pushCycle (F.intrinsic G θ).change n c
        (((ia.symm.trans (F.phiStar G θ n)).trans ib) u =
          ib (FixedPhi.Ordinary.classOf G.actions n g)) ∧
        ∀ w, jb (g.val w) = (ja (c.val (w.map θ.symm))).comp e.symm.toLinearMap
  intro u
  obtain ⟨c,hc⟩ := Submodule.mkQ_surjective (FixedPhi.Ordinary.bounds F.actions n) (ia.symm u)
  have h : ia (FixedPhi.Ordinary.classOf F.actions n c) = u :=
    (congrArg ia hc).trans (ia.apply_symm_apply u)
  refine ⟨c,h,?_,?_⟩
  · rw [← h]
    change ib (F.phiStar G θ n (ia.symm (ia (FixedPhi.Ordinary.classOf F.actions n c)))) = _
    rw [ia.symm_apply_apply]
    exact congrArg ib (FixedPhi.Ordinary.transport_class (F.intrinsic G θ).change n c)
  · intro w
    have hw := originalCechThetaOnEveryRawWord53 F G θ l r (fun xs => ja (c.val xs)) w
    change jb (FixedPhi.Ordinary.push (F.intrinsic G θ).change c.val w) = _
    simpa only [ja, LinearEquiv.symm_apply_apply] using hw

#print axioms originalCechThetaRepresentative53
end ActualCechPhi
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
