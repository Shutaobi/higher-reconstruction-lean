import HigherReconstruction.DiagonalSection31CFOriginalEscapingGroundPair31
import HigherReconstruction.DiagonalSection31CFOriginalGroundReciprocalPhase31

/-! In the same ordered retained pair with an outside ground target,
the lower interval is approached towards one of its two endpoints.
Normalize the horizontal separation positively, keeping its sign;
this identifies the endpoint shared with the upper interval. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index
variable {b m s l : ℕ}

private theorem cf31GroundGap_sign_cases (δ : ℝ) (hδ : δ ≠ 0) :
    δ/|δ| = 1 ∨ δ/|δ| = -1 := by
  by_cases h : 0 < δ
  · left
    rw [abs_of_pos h,div_self hδ]
  · right
    have hn : δ < 0 := lt_of_le_of_ne (le_of_not_gt h) hδ
    rw [abs_of_neg hn,div_neg,div_self hδ]

/-- On the positive-height collar the actual phase after the original
ground forgetting map is the reciprocal expression in η/δ.  The two
signs of that expression are the two ordered endpoint approaches. -/
theorem cf31EscapingGround_sameForgetPhase (C : Index m s l) {η : ℝ} (hη : 0 < η)
    (y : Fin s → ℝ) (x : OpenChart ℝ b (l+1)) (X : OpenChart ℝ (b+1) m)
    (hX : X.val = C.chart η y x.val) (j : Fin l)
    (G : Graph (b+1) m) (e : Slot (b+1) m) (hs : G.src e = moving)
    (ht : G.dst e = Sum.inr (C.split.symm (.inr j))) :
    cf31GroundPairPhase
      (cf31ForgetGroundOrbit G e (C.split.symm (.inr j))
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=b+1) (m:=m)).symm X)) =
      cf31LowerGroundReciprocalPhase (η / C.cf31EscapingGroundGap x.val j) := by
  let U := cf31EscapingGroundRepresentative X
  let B := cf31ForgetGroundConfig G e (C.split.symm (.inr j)) U
  let a := x.val (.inr C.mark)
  let b₀ := x.val (.inr (C.quotient (.inr j)))
  let δ := C.cf31EscapingGroundGap x.val j
  have hδ : δ ≠ 0 := C.cf31EscapingGroundGap_ne x j
  have eB : (B.air (0:Fin 1),(B.real (0:Fin 1),(0:ℝ))) = ((a,η),(b₀,0)) :=
    C.cf31EscapingGround_forget_pair η y x X hX j G e hs
  have ep : U.air (G.src e) = (a,η) := congrArg Prod.fst eB
  have eq : cf31ConfVertex U (G.dst e) = (b₀,0) := by
    rw [ht]
    exact congrArg Prod.snd eB
  have hr := cf31ConfEdge_radii_pos G e U
  rw [ep,eq] at hr
  have hp' : cfAffinePoint31 a η ((0:ℝ),1) = (a,η) := by
    apply Prod.ext
    · change a+η*0 = _
      rw [mul_zero,add_zero]
    · change η*1 = _
      rw [mul_one]
  have hq' : cfAffinePoint31 a η (δ/η,0) = (b₀,0) := by
    apply Prod.ext
    · change a+η*(δ/η) = b₀
      rw [mul_comm η,div_mul_cancel₀ _ hη.ne']
      change a+(b₀-a) = b₀
      ring
    · change η*0 = 0
      rw [mul_zero]
  have hd : 0 < radius (cfAffinePoint31 a η (0,1) - cfAffinePoint31 a η (δ/η,0)) := by
    rw [hp',hq']
    exact hr.1
  have hf : 0 < radius (bar (cfAffinePoint31 a η (0,1)) - cfAffinePoint31 a η (δ/η,0)) := by
    rw [hp',hq']
    exact hr.2
  have hphase := cf31HarmonicPairPhase_affine_of_transformed_pos (0,1) (δ/η,0) a η hη hd hf
  rw [hp',hq'] at hphase
  change cf31GroundPairPhase (cf31ForgetGroundOrbit G e (C.split.symm (.inr j)) (Quotient.mk _ U)) =
    cf31LowerGroundReciprocalPhase (η/δ)
  rw [cf31ForgetGroundOrbit_phase G e _ ht, cf31OrbitEdgePhase_mk]
  calc
    _ = cf31HarmonicPairPhase (a,η) (b₀,0) := by rw [cf31ConfEdgePhase,ep,eq]
    _ = cf31HarmonicPairPhase (0,1) (δ/η,0) := hphase
    _ = cf31LowerGroundPhase (δ/η) := cf31GroundGauge_phase _
    _ = cf31LowerGroundReciprocalPhase (η/δ) := by
      have hh : (η/δ)⁻¹ = δ/η := inv_div _ _
      rw [← hh]
      exact cf31LowerGroundReciprocal_read _ (div_ne_zero hη.ne' hδ)

/-- Both points are retained. The physical approach ε/s is in the
lower interval, of real sign ε; s=0 is the corner also in the upper
interval.  Do not identify the two endpoints just because the phase
has the same value there. -/
theorem cf31EscapingGround_cornerSign (C : Index m s l) {η : ℝ} (hη : 0 < η)
    (x : OpenChart ℝ b (l+1)) (j : Fin l) :
    let δ := C.cf31EscapingGroundGap x.val j
    let ε := δ/|δ|
    let s := η/|δ|
    (ε=1 ∨ ε = -1) ∧ 0<s ∧ ε*s = η/δ := by
  dsimp only
  let δ := C.cf31EscapingGroundGap x.val j
  have hn : δ ≠ 0 := C.cf31EscapingGroundGap_ne x j
  have hp : 0 < |δ| := abs_pos.mpr hn
  refine ⟨cf31GroundGap_sign_cases δ hn, div_pos hη hp, ?_⟩
  change δ / |δ| * (η / |δ|) = η / δ
  by_cases h : 0 < δ
  · rw [abs_of_pos h,div_self hn,one_mul]
  · have hl : δ < 0 := lt_of_le_of_ne (le_of_not_gt h) hn
    rw [abs_of_neg hl,div_neg,div_self hn,div_neg]
    ring

#print axioms cf31EscapingGround_sameForgetPhase
#print axioms cf31EscapingGround_cornerSign
end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
