import HigherReconstruction.PeifferMarkedFullSameChoiceBinary31

/-! Exact boundary discriminator for the original degree-zero arity-two
comparison. This does not say the projected higher primitive agrees with
the chosen crossed-extension coefficient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide
open scoped TensorProduct
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

private theorem markedFullOddInOut31 (z : W.Q) (hz : z ∈ (full W).W (-1)) :
    W.in1 (W.out1 z) = z := by
  change z ∈ W.signedPiece (-1) at hz
  rw [W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)] at hz
  obtain ⟨u, hu⟩ := W.onto1 ⟨z, hz⟩
  change W.in1 u = z at hu
  rw [← hu, W.out1_in1]

theorem markedFullOddBoundary_iff_projection31 (z : W.Q)
    (hz : z ∈ (full W).W (-1)) :
    W.words.fragment.π (W.out1 z) = 0 ↔
      ∃ r : W.Q, r ∈ (full W).W (-2) ∧ (full W).d r = z := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (W.words.fragment.π_zero (W.out1 z)).mp h
    change W.words.d₂ r = W.out1 z at hr
    refine ⟨W.in2 r, ?_, ?_⟩
    · change W.in2 r ∈ W.signedPiece (-2)
      rw [W.signed_nonpos (by decide : (-2 : ℤ) ≤ 0)]
      exact W.mem_in2 r
    · change W.d (W.in2 r) = z
      exact (W.d_in2 r).trans
        ((congrArg (fun u : W.words.U => W.in1 u) hr).trans (markedFullOddInOut31 W z hz))
  · rintro ⟨r, hr, h⟩
    change r ∈ W.signedPiece (-2) at hr
    rw [W.signed_nonpos (by decide : (-2 : ℤ) ≤ 0)] at hr
    obtain ⟨q, hq⟩ := W.onto2 ⟨r, hr⟩
    change W.in2 q = r at hq
    have h' : W.in1 (W.words.d₂ q) = z :=
      (W.d_in2 q).symm.trans ((congrArg (fun v : W.Q => W.d v) hq).trans h)
    rw [← h', W.out1_in1]
    exact W.words.fragment.π_d₂ q

theorem markedFullOddClassZero_iff_projection31 (z : MarkedFullCycle31 W (-1)) :
    markedFullCycleClass31 W (-1) z = 0 ↔
      W.words.fragment.π (W.out1 z.val) = 0 := by
  have h : markedFullCycleClass31 W (-1) z = 0 ↔
      ∃ r : W.Q, r ∈ (full W).W (-2) ∧ (full W).d r = z.val :=
    At.zero_iff z
  exact h.trans (markedFullOddBoundary_iff_projection31 W z.val z.property.1).symm

variable (c : (balanced W).Choice)

theorem markedFullSignedF2SameChoiceResidual_classZero_iff31
    (x y : COS.H (full W) 0) :
    markedFullCycleClass31 W (-1) (markedFullSignedF2SameChoiceResidual31 W c x y) = 0 ↔
      W.words.fragment.π (W.out1
        (markedFullSignedF2Tensor31 W c (zero_add (0 : ℤ)) (x ⊗ₜ[k] y)).val) =
        -(c.v (fullH0 W x) (fullH0 W y)) := by
  refine (markedFullOddClassZero_iff_projection31 W
    (markedFullSignedF2SameChoiceResidual31 W c x y)).trans ?_
  simp only [markedFullSignedF2SameChoiceResidual_val31, map_sub,
    markedFullSameChoiceF2AtZero_project31, sub_eq_zero]

#print axioms markedFullOddBoundary_iff_projection31
#print axioms markedFullOddClassZero_iff_projection31
#print axioms markedFullSignedF2SameChoiceResidual_classZero_iff31
end HigherReconstruction.PeifferBar.Adjoined
