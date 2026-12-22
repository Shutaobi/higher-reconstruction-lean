import HigherReconstruction.DiagonalTargetMaps

/-!
# A criterion for actual graded split generation at a minimal target
Conditions on the initial lifts are only imposed modulo the closed point.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

variable [Fintype I]

abbrev origin (U V : Probe (R k I) p) (n : ℤ) :=
  cut k ((Maps U V).X n) (Finset.univ : Finset I) 0

def Minimal (U : Probe (R k I) p) : Prop := differential U ∈ origin U U 1

theorem minimal_d (hU : Minimal U) (hV : Minimal V) (x : (Maps U V).X n) :
    (Maps U V).d n x ∈ origin U V (n+1) := by
  let r := product (U:=U) (V:=V) (L:=V) (show 1+n=n+1 by omega) x
  let l := (product (U:=U) (V:=U) (L:=V) (show n+1=n+1 by rfl)).flip x
  have a := cut_map r Finset.univ 0 hV
  have b := cut_map l Finset.univ 0 hU
  have t : twist n (l (differential U)) ∈ origin U V (n+1) := by
    unfold twist
    split
    · exact b
    · exact Submodule.neg_mem _ b
  have e : (Maps U V).d n x = r (differential V) - twist n (l (differential U)) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    rw [hom_apply]
    unfold twist
    split <;> rfl
  rw [e]
  exact Submodule.sub_mem _ a t

theorem split_lifts (hL : Minimal L) (hK : Minimal K) (h : NullAt L)
    (d : B → ℤ) (f : ∀ i, (Maps L K).X (d i)) (hf : ∀ i, (Maps L K).d _ (f i) = 0)
    (g : ∀ i, (Maps K L).X (-d i))
    (r : (∑ i, product (neg_add_cancel (d i)) (f i) (g i)) - idMap L ∈ origin L L 0) :
    ∃ g' : ∀ i, (Maps K L).X (-d i), (∀ i, (Maps K L).d _ (g' i) = 0) ∧
      ∃ H : (Maps L L).X (-1),
        (∑ i, product (neg_add_cancel (d i)) (f i) (g' i)) - idMap L = (Maps L L).d (-1) H := by
  let T := h.system d f hf
  have u : T.approximate Finset.univ (idMap L) := by
    refine ⟨g,fun i => minimal_d hK hL (g i),0,?_⟩
    rw [map_zero,sub_zero]
    exact r
  exact T.split (homBasis L.frame L.frame) (homBasis K.frame L.frame) (closed_id L) u

/-- Graded retraction in the homotopy category.  No assertion that the
individual components are homotopy equivalences is imposed. -/
def Retracts (L K : Probe (R k I) p) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (d : B → ℤ) (f : ∀ i, (Maps L K).X (d i))
      (g : ∀ i, (Maps K L).X (-d i)),
    (∀ i, (Maps L K).d _ (f i) = 0) ∧ (∀ i, (Maps K L).d _ (g i) = 0) ∧
    ∃ H : (Maps L L).X (-1),
      (∑ i, product (neg_add_cancel (d i)) (f i) (g i)) - idMap L = (Maps L L).d (-1) H

#print axioms minimal_d
#print axioms split_lifts
end HigherReconstruction.PointRecovery
end
