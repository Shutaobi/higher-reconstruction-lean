import HigherReconstruction.PeifferWindowCriterion
import HigherReconstruction.PeifferOrbitMarked
import HigherReconstruction.PeifferOmegaTransport
import HigherReconstruction.IWWindow

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.SignedCriterionPC
open HHPrimitive PeifferLinear PeifferBridge TwoTerm ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
universe u

variable {k Λ Γ D E : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring Γ] [Algebra k Γ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]

/-- The signed ordinary Hochschild line in its own chart. -/
def signedLine (W : HAdjoin.Data k Λ)
    (P : Parameter k W.words.fragment.H0 D) (s : (balanced W).Choice)
    (p : PeifferBridge.Coefficients (balanced W) s P.actions) (t : (balanced W).Choice) :
    Set P.actions.HH3 :=
  FixedPhi.cyclic (Subring.center D) (P.actions.kappa (-(p.cycle t)))

/-- Both sides are sets in the target chart, with a map of classes induced
by exactly θ. The source and target reduced rings are not identified. -/
def sameSignedLine
    (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
    (P : Parameter k W.words.fragment.H0 D) (Q : Parameter k Z.words.fragment.H0 E)
    (θ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
    (s : (balanced W).Choice) (r : (balanced Z).Choice)
    (p : PeifferBridge.Coefficients (balanced W) s P.actions)
    (q : PeifferBridge.Coefficients (balanced Z) r Q.actions)
    (t : (balanced W).Choice) (v : (balanced Z).Choice) : Prop :=
  let c : FixedPhi.Change P.actions Q.actions θ := (P.intrinsic Q θ).change
  let sourceLine : Set P.actions.HH3 := signedLine W P s p t
  let targetLine : Set Q.actions.HH3 := signedLine Z Q r q v
  Set.image (fun x : P.actions.HH3 => (c.transportEquiv x : Q.actions.HH3)) sourceLine = targetLine

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2600000 in
theorem window_iff_sameSignedLine
    (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
    [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
    (P : Parameter k W.words.fragment.H0 D) (Q : Parameter k Z.words.fragment.H0 E)
    (θ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
    (s : (balanced W).Choice) (r : (balanced Z).Choice)
    (p : PeifferBridge.Coefficients (balanced W) s P.actions)
    (q : PeifferBridge.Coefficients (balanced Z) r Q.actions)
    (t : (balanced W).Choice) (v : (balanced Z).Choice) :
    windowOver W Z θ ↔ sameSignedLine W Z P Q θ s r p q t v := by
  let c : FixedPhi.Change P.actions Q.actions θ := (P.intrinsic Q θ).change
  have h := window_cyclic W Z θ p q Q.dualFrame c t v
  have ls : FixedPhi.cyclic (Subring.center D) (P.actions.kappa (p.cycle t)) =
      signedLine W P s p t := p.cyclic_transfer (TwoTerm.canonical p t).toTransfer t
  have rs : FixedPhi.cyclic (Subring.center E) (Q.actions.kappa (q.cycle v)) =
      signedLine Z Q r q v := q.cyclic_transfer (TwoTerm.canonical q v).toTransfer v
  have img := congrArg (fun L : Set P.actions.HH3 =>
    Set.image (fun x : P.actions.HH3 => (c.transportEquiv x : Q.actions.HH3)) L) ls
  exact h.trans ⟨fun e => img.symm.trans (e.trans rs),
    fun e => img.trans (e.trans rs.symm)⟩

#print axioms signedLine
#print axioms sameSignedLine
#print axioms window_iff_sameSignedLine
end HigherReconstruction.PeifferBar.Adjoined.SignedCriterionPC
end
