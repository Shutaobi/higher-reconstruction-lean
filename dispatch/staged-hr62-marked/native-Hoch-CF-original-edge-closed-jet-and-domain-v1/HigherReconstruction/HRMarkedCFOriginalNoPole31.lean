import HigherReconstruction.HHAngularGraphGround
import HigherReconstruction.DiagonalAngularFaceStarDomain

/-! No open-chart pole in either exact rational propagator for an
admissible original CF edge. Direct noncollision and reflected
positive/negative heights are genuinely different reasons. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 125000

theorem cfRadius_pos_of_ne31 (x : K × K) (h : x ≠ 0) : 0 < radius x := by
  have hp (t : K) (ht : t ≠ 0) : 0 < t*t := by
    rcases lt_or_gt_of_ne ht with hn|hp
    · exact mul_pos_of_neg_of_neg hn hn
    · exact mul_pos hp hp
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := by
      intro he
      apply h
      exact Prod.ext h₁ he
    simpa only [radius,h₁,zero_mul,zero_add] using hp x.2 h₂
  · exact add_pos_of_pos_of_nonneg (hp x.1 h₁) (mul_self_nonneg _)

theorem cfOriginalDirectRadius_ne31 (x : OpenChart K b m) (i : Fin (b+1)) (j : Vertex b m)
    (proper : j ≠ .inl i) : radius (point x.val j - aerial x.val i) ≠ 0 := by
  have ne : point x.val j ≠ aerial x.val i := by
    cases j with
    | inl j =>
      intro h
      exact proper (congrArg Sum.inl (x.property.2.1 h))
    | inr j =>
      intro h
      exact (ne_of_gt (x.property.1 i)) (congrArg Prod.snd h).symm
  exact ne_of_gt (cfRadius_pos_of_ne31 _ (sub_ne_zero.mpr ne))

theorem cfOriginalReflectedRadius_ne31 (x : OpenChart K b m) (i : Fin (b+1)) (j : Vertex b m) :
    radius (point x.val j - bar (aerial x.val i)) ≠ 0 := by
  have h₁ : 0 ≤ (point x.val j).2 := by
    cases j with
    | inl j => exact le_of_lt (x.property.1 j)
    | inr j => exact le_rfl
  have h₂ : (bar (aerial x.val i)).2 < 0 := neg_lt_zero.mpr (x.property.1 i)
  have ne : point x.val j ≠ bar (aerial x.val i) := by
    intro h
    exact (not_le_of_gt h₂) ((congrArg Prod.snd h) ▸ h₁)
  exact ne_of_gt (cfRadius_pos_of_ne31 _ (sub_ne_zero.mpr ne))

theorem cfOriginalGraph_noPole31 (G : Graph b m) (x : OpenChart K b m) (e : Slot b m) :
    radius (point x.val (G.dst e) - aerial x.val (G.src e)) ≠ 0 ∧
      radius (point x.val (G.dst e) - bar (aerial x.val (G.src e))) ≠ 0 :=
  ⟨cfOriginalDirectRadius_ne31 x (G.src e) (G.dst e) (G.proper e),
    cfOriginalReflectedRadius_ne31 x (G.src e) (G.dst e)⟩

#print axioms cfOriginalDirectRadius_ne31
#print axioms cfOriginalReflectedRadius_ne31
#print axioms cfOriginalGraph_noPole31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
