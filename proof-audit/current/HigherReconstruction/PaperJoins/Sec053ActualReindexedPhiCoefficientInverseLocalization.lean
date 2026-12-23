import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry ResidueDual
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
attribute [local instance] cechKModule51
universe u
variable {k A B A' B' D E : Type u} [Field k]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)]

private theorem reindexDualValue53 (F : Parameter k A D) (a : A ≃ₐ[k] A')
    (x : Omega k D) : (F.intrinsic (F.reindex a) a).dual x = x := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  have h := (F.intrinsic (F.reindex a) a).dual_apply x z
  rwa [F.reindex_loc a z] at h

theorem reindexedLiteralDual53 (F : Parameter k A D) (G : Parameter k B E)
    (a : A ≃ₐ[k] A') (b : B ≃ₐ[k] B') (p : A' ≃ₐ[k] B') (x : Omega k D) :
    ((F.reindex a).intrinsic (G.reindex b) p).dual x =
      (F.intrinsic G ((a.trans p).trans b.symm)).dual x := by
  let s := (a.trans p).trans b.symm
  have sb : s.trans b = a.trans p := by
    ext y
    exact b.apply_symm_apply (p (a y))
  calc
    _ = ((F.reindex a).intrinsic (G.reindex b) p).dual
        ((F.intrinsic (F.reindex a) a).dual x) :=
      congrArg _ (reindexDualValue53 F a x).symm
    _ = (F.intrinsic (G.reindex b) (a.trans p)).dual x :=
      (F.intrinsic_dual_trans (F.reindex a) (G.reindex b) a p x).symm
    _ = (F.intrinsic (G.reindex b) (s.trans b)).dual x :=
      congrArg (fun f => (F.intrinsic (G.reindex b) f).dual x) sb.symm
    _ = (G.intrinsic (G.reindex b) b).dual ((F.intrinsic G s).dual x) :=
      F.intrinsic_dual_trans G (G.reindex b) s b x
    _ = _ := reindexDualValue53 G b _

variable {R S M N : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [AddCommGroup N] [Module S N]
    [Module k N] [IsScalarTower k S N]
    (F : Parameter k (Stable R M) D) (G : Parameter k (Stable S N) E)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
    (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 1100000 in
/-- These are the actual charts that occur in literalMarkedParameterSquare53's theta.
At every word their coefficient change is the dual of inverse localization. -/
theorem literalReindexedHHFormula53 (p : (C R M).A k ≃ₐ[k] (C S N).A k) :
    let aa := actual (T:=R) (M:=M) k
    let bb := actual (T:=S) (M:=N) k
    let s := (aa.trans p).trans bb.symm
    let a := originalStableToH0Cech51 (R:=R) (M:=M) k l.t
    let b := originalStableToH0Cech51 (R:=S) (M:=N) k r.t
    let e := originalUnreducedThetaLoc53 F G s l r
    let q := (a.symm.trans e).trans b
    let jA := (omegaOnUnreducedCech51 AlgEquiv.refl F l).trans
      (originalStableToH0Dual51 (R:=R) (M:=M) k l.t)
    let jB := (omegaOnUnreducedCech51 AlgEquiv.refl G r).trans
      (originalStableToH0Dual51 (R:=S) (M:=N) k r.t)
    ∀ (f : List ((C R M).A k) → originalCechOmega51 k R ((C R M).A k) l.t)
      (w : List ((C S N).A k)) (y : Loc.H r.t ((C S N).A k)),
    jB (FixedPhi.Ordinary.push ((F.reindex aa).intrinsic (G.reindex bb) p).change
      (fun u => jA.symm (f u)) w) y = f (w.map p.symm) (q.symm y) := by
  intro aa bb s a b e q jA jB f w y
  let x := jA.symm (f (w.map p.symm))
  let z := e.symm (b.symm y)
  have ha : jA x (a z) = omegaOnUnreducedCech51 AlgEquiv.refl F l x z := by
    change omegaOnUnreducedCech51 AlgEquiv.refl F l x (a.symm (a z)) = _
    rw [a.symm_apply_apply]
  have hx : jA x = f (w.map p.symm) := jA.apply_symm_apply _
  have he := originalUnreducedTheta_dual53 F G s l r x z
  change omegaOnUnreducedCech51 AlgEquiv.refl G r ((F.intrinsic G s).dual x)
    (e (e.symm (b.symm y))) = omegaOnUnreducedCech51 AlgEquiv.refl F l x z at he
  rw [e.apply_symm_apply] at he
  change omegaOnUnreducedCech51 AlgEquiv.refl G r
    (((F.reindex aa).intrinsic (G.reindex bb) p).dual x) (b.symm y) =
      f (w.map p.symm) (a z)
  rw [reindexedLiteralDual53 F G aa bb p x]
  exact he.trans (ha.symm.trans (congrArg (fun g => g (a z)) hx))

#print axioms reindexedLiteralDual53
#print axioms literalReindexedHHFormula53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
