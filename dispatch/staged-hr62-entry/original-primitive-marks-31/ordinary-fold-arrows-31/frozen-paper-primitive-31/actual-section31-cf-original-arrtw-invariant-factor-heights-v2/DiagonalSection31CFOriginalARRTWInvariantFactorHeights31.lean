import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWConjugateEllipsoid31
import Mathlib.Topology.Order.OrderClosed
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

/-! Nonnegative original aerial heights in each reflection-invariant
factor of the actual canonical ARRTW closure. Such a factor has
zero imaginary center before taking the limit, by the same labelled
reflection. No half-plane height is asserted in an asymmetric factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

private theorem cf31ARRTWOriginalInvariantCenterImag31 (U : CFConfPlus31 ℝ b n)
    (S : Finset (CFDoubleLabels31 b n))
    (hS : S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = S) :
    (cf31ARRTWClusterCenter31 S (cf31DoubleOpenPoint U)).2 = 0 := by
  have e := (cf31ARRTWOpenCluster_conjugate31 U S).1
  change cf31ARRTWClusterCenter31 (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)
    (cf31DoubleOpenPoint U) =
      bar (cf31ARRTWClusterCenter31 S (cf31DoubleOpenPoint U)) at e
  rw [hS] at e
  have h : (cf31ARRTWClusterCenter31 S (cf31DoubleOpenPoint U)).2 =
      -(cf31ARRTWClusterCenter31 S (cf31DoubleOpenPoint U)).2 := congrArg Prod.snd e
  linarith only [h]

theorem cf31ARRTWInvariantFactor_aerialHeight31 (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (i : Fin (b+1)) (hi : .inl i ∈ B.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    0 ≤ ((w B).val ⟨.inl i,hi⟩).2 := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let j : ↥B.val := ⟨.inl i,hi⟩
  let t (w : X) := ((w B).val j).2
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥B.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have ht : Continuous t := ((continuous_apply j).comp (hval.comp (continuous_apply B))).snd
  have hA : IsClosed {w : X | 0 ≤ t w} := isClosed_le continuous_const ht
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ {w : X | 0 ≤ t w} := by
    rintro _ ⟨U,rfl⟩
    let z := cf31DoubleOpenPoint U
    let r := cf31ARRTWClusterRadius31 B.val z
    have hr : 0 < r := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective U)
    have he := (cf31ARRTWOpenEllipsoid_at31 U B j).trans
      (cf31ARRTWOpenClusterToRaw31 U B.val ⟨j.val,j.property⟩ j.val)
    change 0 ≤ ((cf31ARRTWOpenEllipsoid31 U B).val j).2
    rw [he]
    change 0 ≤ r⁻¹ * ((U.air i).2 - (cf31ARRTWClusterCenter31 B.val z).2)
    rw [cf31ARRTWOriginalInvariantCenterImag31 U B.val hB,sub_zero]
    exact (mul_pos (inv_pos.mpr hr) (U.positive i)).le
  exact closure_minimal hinc hA hw

theorem cf31ARRTWInvariantFactor_groundHeight31 (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (i : Fin n) (hi : .inr (.inr i) ∈ B.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    ((w B).val ⟨.inr (.inr i),hi⟩).2 = 0 := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let j : ↥B.val := ⟨.inr (.inr i),hi⟩
  let t (w : X) := ((w B).val j).2
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥B.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have ht : Continuous t := ((continuous_apply j).comp (hval.comp (continuous_apply B))).snd
  have hA : IsClosed {w : X | t w = 0} := isClosed_eq ht continuous_const
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ {w : X | t w = 0} := by
    rintro _ ⟨U,rfl⟩
    let z := cf31DoubleOpenPoint U
    let r := cf31ARRTWClusterRadius31 B.val z
    have he := (cf31ARRTWOpenEllipsoid_at31 U B j).trans
      (cf31ARRTWOpenClusterToRaw31 U B.val ⟨j.val,j.property⟩ j.val)
    change ((cf31ARRTWOpenEllipsoid31 U B).val j).2 = 0
    rw [he]
    change r⁻¹ * ((0:ℝ) - (cf31ARRTWClusterCenter31 B.val z).2) = 0
    rw [cf31ARRTWOriginalInvariantCenterImag31 U B.val hB,sub_self,mul_zero]
  exact closure_minimal hinc hA hw

#print axioms cf31ARRTWInvariantFactor_aerialHeight31
#print axioms cf31ARRTWInvariantFactor_groundHeight31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
