import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarDomain31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarAdjacent31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentScalarSlots31
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Ring

/-! Homeomorphism of the relative-open original invariant triple collar.
The chart is installed on the SAME all-subset compact closure. The
opposite retained triple is reconstructed because its two ground
labels stay separated from the chosen collision on this domain.
This is the topological chart, not yet an oriented smooth atlas. -/
noncomputable section
open Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31COneTwoTriples_distinctSign31 (j k : Fin 2) (h : k ≠ j) :
    cf31COneTwoGroundSide31 k = -cf31COneTwoGroundSide31 j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have hk : k = 1 := by omega
    subst k
    norm_num [cf31COneTwoGroundSide31]
  · have hk : k = 0 := by omega
    subst k
    norm_num [cf31COneTwoGroundSide31]

private theorem cf31COneTwoTriple_factorEqOfDirection31 (j : Fin 2)
    (w z : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (h : cf31COneTwoTripleDirection31 j w.val = cf31COneTwoTripleDirection31 j z.val) :
    w.val (cf31COneTwoTriple31 j) = z.val (cf31COneTwoTriple31 j) := by
  obtain ⟨wp,wc,wg⟩ := cf31COneTwoTripleDirection_slots31 j w.val w.property
  obtain ⟨zp,zc,zg⟩ := cf31COneTwoTripleDirection_slots31 j z.val z.property
  have ep : (w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j) =
    (z.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j) := by
    rw [wp,zp,h]
  have ec : (w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleLower31 j) =
    (z.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleLower31 j) := by
    rw [wc,zc,h]
  have eg : (w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j) =
    (z.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j) := by
    rw [wg,zg,h]
  apply Subtype.ext
  funext i
  have hi : i.val ∈ ({(.inl 0 : CFDoubleLabels31 0 2),.inr (.inl 0),.inr (.inr j)} :
      Finset (CFDoubleLabels31 0 2)) := i.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with he | he | he
  · have ei : i = cf31COneTwoTripleUpper31 j := Subtype.ext he
    rw [ei]
    exact ep
  · have ei : i = cf31COneTwoTripleLower31 j := Subtype.ext he
    rw [ei]
    exact ec
  · have ei : i = cf31COneTwoTripleGround31 j := Subtype.ext he
    rw [ei]
    exact eg

abbrev CF31COneTwoReadAmbient31 := (Fin 2) → CF31COneTwoCollarScalar31

/-- Both labelled reads of the same original compact carrier form a
closed embedding in ordinary real scalars. No arbitrary face
embedding or alternate completion enters the topology. -/
def cf31COneTwoBothCollarReads31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    CF31COneTwoReadAmbient31 :=
  fun j => cf31COneTwoNativeCollarRead31 j w

theorem cf31COneTwoBothCollarReads_embedding31 :
    IsClosedEmbedding cf31COneTwoBothCollarReads31 := by
  letI : CompactSpace (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  have hC : Continuous cf31COneTwoBothCollarReads31 :=
    continuous_pi cf31COneTwoNativeCollarRead_continuous31
  refine hC.isClosedEmbedding ?_
  intro w z e
  have e₀ := congrArg (fun H : CF31COneTwoReadAmbient31 => H 0) e
  have hX := congrArg (fun t : CF31COneTwoCollarScalar31 => t.1) e₀
  have hH := congrArg (fun t : CF31COneTwoCollarScalar31 => t.2.1) e₀
  have hD := congrArg (fun t : CF31COneTwoCollarScalar31 => t.2.2.1) e₀
  have hP := cf31COneTwoParent_factorEqOfScalar31 w.val z.val w.property z.property hX hH hD
  have hT (i : Fin 2) : w.val (cf31COneTwoTriple31 i) = z.val (cf31COneTwoTriple31 i) :=
    cf31COneTwoTriple_factorEqOfDirection31 i w z
      (congrArg (fun H : CF31COneTwoReadAmbient31 => (H i).2.2.2.1) e)
  apply Subtype.ext
  exact cf31COneTwoThreeFactor_injOn31 w.property z.property (Prod.ext hP (funext hT))

def cf31COneTwoTripleChartTarget31 (j : Fin 2) : Set CF31COneTwoCollarParameters31 :=
  cf31COneTwoCollarQuadrant31 ∩ cf31COneTwoCollarParameterOpen31 j

theorem cf31COneTwoCollarOppositeDelta_ne31 (j : Fin 2)
    (p : CF31COneTwoCollarParameters31) (hp : p ∈ cf31COneTwoCollarParameterOpen31 j) :
    p.1*p.2.1+cf31COneTwoGroundSide31 j*cf31COneTwoCollarD31 j p.1 p.2.1 p.2.2 ≠ 0 := by
  let δ := p.1*p.2.1
  let s := cf31COneTwoGroundSide31 j
  let D := cf31COneTwoCollarD31 j p.1 p.2.1 p.2.2
  change δ+s*D ≠ 0
  have hs' : |cf31COneTwoGroundSide31 j| = 1 := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · norm_num [cf31COneTwoGroundSide31]
    · norm_num [cf31COneTwoGroundSide31]
  change |s| = 1 at hs'
  have hmain : |δ| < D := hp.2
  have hD : 0 < D := lt_of_le_of_lt (abs_nonneg _) hmain
  intro e
  have e' : δ = -s*D := by
    calc
      δ = -(s*D) := by linarith only [e]
      _ = -s*D := (neg_mul _ _).symm
  have eabs : |δ| = D := by
    calc
      |δ| = |(-s)*D| := congrArg abs e'
      _ = D := by rw [abs_mul,abs_neg,hs',one_mul,abs_of_pos hD]
  exact (ne_of_lt hmain) eabs

def cf31COneTwoCollarOppositeDelta31 (j : Fin 2) (p : CF31COneTwoCollarParameters31) : ℝ :=
  p.1*p.2.1+cf31COneTwoGroundSide31 j*cf31COneTwoCollarD31 j p.1 p.2.1 p.2.2

def cf31COneTwoCollarOppositeScale31 (j : Fin 2) (p : CF31COneTwoCollarParameters31) : ℝ :=
  cf31COneTwoTripleRadius31 (cf31COneTwoCollarOppositeDelta31 j p) (p.1*p.2.2)

theorem cf31COneTwoCollarOppositeScale_pos31 (j : Fin 2) (p : CF31COneTwoCollarParameters31)
    (hp : p ∈ cf31COneTwoCollarParameterOpen31 j) : 0 < cf31COneTwoCollarOppositeScale31 j p := by
  have hd : cf31COneTwoCollarOppositeDelta31 j p ≠ 0 := cf31COneTwoCollarOppositeDelta_ne31 j p hp
  change 0 < Real.sqrt ((2/3:ℝ)*(cf31COneTwoCollarOppositeDelta31 j p)^2+2*(p.1*p.2.2)^2)
  have hsq := sq_nonneg (cf31COneTwoCollarOppositeDelta31 j p)
  have hne : (cf31COneTwoCollarOppositeDelta31 j p)^2 ≠ 0 := pow_ne_zero 2 hd
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (lt_of_le_of_ne hsq (Ne.symm hne))) (mul_nonneg (by norm_num) (sq_nonneg _)))

def cf31COneTwoAllCollarPredict31 (j : Fin 2) (p : CF31COneTwoCollarParameters31) :
    CF31COneTwoReadAmbient31 :=
  let t := cf31COneTwoCollarValue31 j p
  let d := cf31COneTwoCollarOppositeDelta31 j p
  let R := cf31COneTwoCollarOppositeScale31 j p
  fun k => if k = j then t else (t.1,t.2.1,t.2.2.1,(d/R,t.2.1/R),R)

theorem cf31COneTwoAllCollarPredict_read31 (j : Fin 2) (p : CF31COneTwoCollarParameters31)
    (hp : p ∈ cf31COneTwoCollarParameterOpen31 j)
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (e : cf31COneTwoNativeCollarRead31 j w = cf31COneTwoCollarValue31 j p) :
    cf31COneTwoBothCollarReads31 w = cf31COneTwoAllCollarPredict31 j p := by
  let r := p.1
  let u := p.2.1
  let v := p.2.2
  let D := cf31COneTwoCollarD31 j r u v
  have eX : cf31COneTwoParentX31 w.val = cf31COneTwoCollarX31 j r u v := congrArg Prod.fst e
  have eH : cf31COneTwoParentH31 w.val = r*v :=
    congrArg (fun z : CF31COneTwoCollarScalar31 => z.2.1) e
  have eD : cf31COneTwoParentD31 w.val = D :=
    congrArg (fun z : CF31COneTwoCollarScalar31 => z.2.2.1) e
  funext k
  by_cases hk : k = j
  · subst k
    simpa only [cf31COneTwoBothCollarReads31,cf31COneTwoAllCollarPredict31,if_pos rfl] using e
  have eδ : cf31COneTwoParentDelta31 k (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val) =
      cf31COneTwoCollarOppositeDelta31 j p := by
    rw [eX,eD]
    change r*u+cf31COneTwoGroundSide31 j*D/2-cf31COneTwoGroundSide31 k*D/2 =
      r*u+cf31COneTwoGroundSide31 j*D
    rw [cf31COneTwoTriples_distinctSign31 j k hk]
    ring
  let q := cf31COneTwoTripleDirection31 k w.val
  let R := cf31COneTwoCollarOppositeScale31 j p
  have hR : 0 < R := cf31COneTwoCollarOppositeScale_pos31 j p hp
  obtain ⟨hx,hy,hs⟩ := cf31COneTwoActualTripleScale_read31 k w.val w.property
  have es : cf31COneTwoActualTripleScale31 k w.val = R := by
    rw [eδ,eH] at hs
    exact hs
  rw [eδ,es] at hx
  rw [eH,es] at hy
  have eq : q = (cf31COneTwoCollarOppositeDelta31 j p/R,r*v/R) := by
    apply Prod.ext
    · change q.1 = cf31COneTwoCollarOppositeDelta31 j p/R
      exact (eq_div_iff hR.ne').mpr ((mul_comm _ _).trans hx.symm)
    · change q.2 = r*v/R
      exact (eq_div_iff hR.ne').mpr ((mul_comm _ _).trans hy.symm)
  simp only [cf31COneTwoBothCollarReads31,cf31COneTwoAllCollarPredict31,if_neg hk]
  exact Prod.ext eX (Prod.ext eH (Prod.ext eD (Prod.ext eq es)))

#print axioms cf31COneTwoBothCollarReads_embedding31
#print axioms cf31COneTwoCollarOppositeDelta_ne31
#print axioms cf31COneTwoCollarOppositeScale_pos31
#print axioms cf31COneTwoAllCollarPredict_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
