import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import HigherReconstruction.DiagonalAngularFaceStarDomain

/-! The actual outside ground label stays in the same frozen S₂ collar
with one moving aerial source.  For this ordered retained pair, the
nonzero horizontal gap chooses which real-real corner is approached.
No labels on the lower and upper intervals are interchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index
variable {b m s l : ℕ}

def cf31EscapingGroundGap (C : Index m s l) (x : Chart ℝ b (l+1)) (j : Fin l) : ℝ :=
  x (.inr (C.quotient (.inr j))) - x (.inr C.mark)

theorem cf31EscapingGroundGap_ne (C : Index m s l) (x : OpenChart ℝ b (l+1)) (j : Fin l) :
    C.cf31EscapingGroundGap x.val j ≠ 0 := by
  intro h
  have h₀ : x.val (.inr (C.quotient (.inr j))) = x.val (.inr C.mark) := sub_eq_zero.mp h
  have hj : C.quotient (.inr j) = C.mark := x.property.2.2.injective h₀
  have hC : (Sum.inr j : Fin 1 ⊕ Fin l) = Sum.inl 0 := C.quotient.injective hj
  cases hC

def cf31EscapingGroundRepresentative
    (X : OpenChart ℝ (b+1) m) : CFConfPlus31 ℝ (b+1) m :=
  cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X

theorem cf31EscapingGround_forget_pair (C : Index m s l) (η : ℝ)
    (y : Fin s → ℝ) (x : OpenChart ℝ b (l+1)) (X : OpenChart ℝ (b+1) m)
    (hX : X.val = C.chart η y x.val) (j : Fin l)
    (G : Graph (b+1) m) (e : Slot (b+1) m) (hs : G.src e = moving) :
    let B := cf31ForgetGroundConfig G e (C.split.symm (.inr j)) (cf31EscapingGroundRepresentative X)
    (B.air (0:Fin 1),(B.real (0:Fin 1), (0:ℝ))) =
      ((x.val (.inr C.mark),η), (x.val (.inr (C.quotient (.inr j))), (0:ℝ))) := by
  dsimp only
  apply Prod.ext
  · change cfAffinePoint31 0 1 (aerial X.val (G.src e)) = _
    rw [hs,hX,C.moving_point]
    apply Prod.ext
    · change (0:ℝ)+1*x.val (.inr C.mark) = _
      rw [one_mul,zero_add]
    · change (1:ℝ)*η = _
      rw [one_mul]
  · apply Prod.ext
    · change (0:ℝ)+1*X.val (.inr (C.split.symm (.inr j))) = _
      rw [one_mul,zero_add,hX]
      simp only [chart,Equiv.apply_symm_apply,Sum.elim_inr]
    · rfl

theorem cf31EscapingGround_tangent_zero (C : Index m s l) (j : Fin l)
    (y dy : Fin s → ℝ) (x u : Chart ℝ b (l+1)) :
    form (C.chart 0 y x) (C.tangentChart 0 dy u) (moving : Fin (b+2))
      (.inr (C.split.symm (.inr j))) = 0 := by
  rw [C.moving_outside_ground]
  unfold ManyGrounds.movingOther
  rw [neg_zero,sub_self]

#print axioms cf31EscapingGroundGap_ne
#print axioms cf31EscapingGround_forget_pair
#print axioms cf31EscapingGround_tangent_zero
end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
