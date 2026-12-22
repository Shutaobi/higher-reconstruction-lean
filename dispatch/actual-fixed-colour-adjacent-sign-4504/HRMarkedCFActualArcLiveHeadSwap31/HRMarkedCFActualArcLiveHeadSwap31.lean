import HigherReconstruction.HRMarkedCFActualArcStockWord31
import HigherReconstruction.HRMarkedCFActualArcPairInterchange31

/-! Compute the sign of interchanging the first two actual edges in
a live parent coefficient. The dynamic state after both arrows is
the same, and the odd sign includes the target exchange. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1350000

theorem cfActualArcWordHeadSwap_live31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (a f : CFActualColouredArc31 b m I) (r : List (CFActualColouredArc31 b m I))
    (hs : Small s) (ha : 0<s (a.1.1,a.2)) (hf : 0<remaining s (a.1.1,a.2) (f.1.1,f.2)) :
    cfActualArcWordExponent31 s d (a::f::r)+cfActualArcShared31 a.1 f.1 a.2 f.2 =
      cfActualArcWordExponent31 s d (f::a::r)+1-2*cfActualArcDebitPair31 a.1 f.1 a.2 f.2 := by
  have hle : remaining s (a.1.1,a.2) (f.1.1,f.2) ≤ s (f.1.1,f.2) := by
    unfold remaining
    split <;> omega
  have hF : 0<s (f.1.1,f.2) := lt_of_lt_of_le hf hle
  have H := cfActualArcPairInterchange31 a.1 f.1 a.2 f.2
    (cfActualArcNoDualCollision31 a.1 f.1 a.2 f.2 s hs hf)
  simp only [cfActualArcWordExponent31]
  rw [cfActualArcCrossSpend31 f.1 a.1 f.2 a.2 s d ha,
    cfActualArcCrossSpend31 a.1 f.1 a.2 f.2 s d hF,
    cfActualRemaining_comm31 s (a.1.1,a.2) (f.1.1,f.2),
    cfActualArcBody_comm31 f.1 a.1 f.2 a.2 d]
  linear_combination H

theorem cfActualArcWordSwap_live31 [Fintype I] (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (a f : CFActualColouredArc31 b m I) (l r : List (CFActualColouredArc31 b m I))
    (hs : Small s) (live : consume s (cfActualArcSites31 (l++a::f::r)) ≠ 0) :
    cfActualArcWordExponent31 s d (l++a::f::r)+cfActualArcShared31 a.1 f.1 a.2 f.2 =
      cfActualArcWordExponent31 s d (l++f::a::r)+1-2*cfActualArcDebitPair31 a.1 f.1 a.2 f.2 := by
  let s' := cfActualArcStockAfter31 s l
  let d' := cfActualArcBodyAfter31 d l
  have hv : consume s' (cfActualArcSites31 (a::f::r)) ≠ 0 :=
    cfActualArcConsumeSuffix_live31 s l (a::f::r) live
  have ha : 0<s' (a.1.1,a.2) := by
    by_contra nh
    have h0 : s' (a.1.1,a.2)=0 := Nat.eq_zero_of_not_pos nh
    exact hv (by simp [cfActualArcSites31,consume,h0])
  have hf : 0<remaining s' (a.1.1,a.2) (f.1.1,f.2) := by
    by_contra nh
    have h0 : remaining s' (a.1.1,a.2) (f.1.1,f.2)=0 := Nat.eq_zero_of_not_pos nh
    exact hv (by simp [cfActualArcSites31,consume,h0])
  have H := cfActualArcWordHeadSwap_live31 s' d' a f r (cfActualArcStockAfter_small31 s hs l) ha hf
  rw [cfActualArcWordExponent_append31 s d l (a::f::r),
    cfActualArcWordExponent_append31 s d l (f::a::r)]
  change cfActualArcWordExponent31 s d l+cfActualArcWordExponent31 s' d' (a::f::r)+_ =
    cfActualArcWordExponent31 s d l+cfActualArcWordExponent31 s' d' (f::a::r)+1-_
  omega

#print axioms cfActualArcWordHeadSwap_live31
#print axioms cfActualArcWordSwap_live31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
