import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import HigherReconstruction.DiagonalAngularFaceStarDomain

/-! For the original one-moving-aerial S₂ collar, retain the moving
source and one fixed aerial target, in that order.  The same open
forgetting map can be read in the gauge putting the retained target
at i.  The chart formula extends algebraically to the upper eyelid;
it is not a construction of the global compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index
variable {b m s l : ℕ}

def cf31EscapingAerialSource (C : Index m s l) (x : Chart ℝ b (l+1))
    (i : Fin (b+1)) (η : ℝ) : ℝ × ℝ :=
  cfAffinePointNormalize31 (aerial x i).1 (aerial x i).2 (x (.inr C.mark),η)

theorem cf31EscapingAerialSource_at_zero (C : Index m s l)
    (x : Chart ℝ b (l+1)) (i : Fin (b+1)) :
    C.cf31EscapingAerialSource x i 0 = (((x (.inr C.mark))-(aerial x i).1)/(aerial x i).2,0) := by
  apply Prod.ext
  · rfl
  · exact zero_div _

private def cf31CollarRepresentative
    (C : Index m s l) (η : ℝ) (y : Fin s → ℝ) (x : Chart ℝ b (l+1))
    (X : OpenChart ℝ (b+1) m) (_hX : X.val = C.chart η y x) :
    CFConfPlus31 ℝ (b+1) m :=
  cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X

private theorem cf31CollarRepresentative_air (C : Index m s l) (η : ℝ)
    (y : Fin s → ℝ) (x : Chart ℝ b (l+1)) (X : OpenChart ℝ (b+1) m)
    (hX : X.val = C.chart η y x) (j : Fin (b+2)) :
    (C.cf31CollarRepresentative η y x X hX).air j = aerial (C.chart η y x) j := by
  change cfAffinePoint31 0 1 (aerial X.val j) = aerial (C.chart η y x) j
  rw [hX]
  apply Prod.ext
  · change (0:ℝ)+1*(aerial (C.chart η y x) j).1 = _
    rw [one_mul,zero_add]
  · change (1:ℝ)*(aerial (C.chart η y x) j).2 = _
    rw [one_mul]

theorem cf31EscapingAerial_forget_pair (C : Index m s l) (η : ℝ)
    (y : Fin s → ℝ) (x : OpenChart ℝ b (l+1)) (X : OpenChart ℝ (b+1) m)
    (hX : X.val = C.chart η y x.val) (i : Fin (b+1))
    (G : Graph (b+1) m) (e : Slot (b+1) m) (hs : G.src e = moving)
    (ht : G.dst e = Sum.inl (embed i)) :
    let U := C.cf31CollarRepresentative η y x.val X hX
    let B := cf31ForgetAerialConfig G e (embed i) ht U
    (B.air (0:Fin 2), B.air (1:Fin 2)) = ((x.val (.inr C.mark),η),aerial x.val i) := by
  dsimp only
  apply Prod.ext
  · change (C.cf31CollarRepresentative η y x.val X hX).air (G.src e) = _
    rw [hs, C.cf31CollarRepresentative_air, C.moving_point]
  · change (C.cf31CollarRepresentative η y x.val X hX).air (embed i) = _
    rw [C.cf31CollarRepresentative_air, C.aerial_embed]

theorem cf31EscapingAerial_sameForgetPhase (C : Index m s l) (η : ℝ)
    (y : Fin s → ℝ) (x : OpenChart ℝ b (l+1)) (X : OpenChart ℝ (b+1) m)
    (hX : X.val = C.chart η y x.val) (i : Fin (b+1))
    (G : Graph (b+1) m) (e : Slot (b+1) m) (hs : G.src e = moving)
    (ht : G.dst e = Sum.inl (embed i)) :
    cf31AerialPairPhase
      (cf31ForgetAerialOrbit G e (embed i) ht
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=b+1) (m:=m)).symm X)) =
      cf31HarmonicPairPhase (C.cf31EscapingAerialSource x.val i η) ((0:ℝ),1) := by
  let U := C.cf31CollarRepresentative η y x.val X hX
  let B := cf31ForgetAerialConfig G e (embed i) ht U
  have eB : (B.air (0:Fin 2),B.air (1:Fin 2)) = ((x.val (.inr C.mark),η),aerial x.val i) :=
    C.cf31EscapingAerial_forget_pair η y x X hX i G e hs ht
  have he₀ : B.air (0:Fin 2) = (x.val (.inr C.mark),η) := congrArg Prod.fst eB
  have he₁ : B.air (1:Fin 2) = aerial x.val i := congrArg Prod.snd eB
  have eU₀ : U.air (G.src e) = (x.val (.inr C.mark),η) := he₀
  have eU₁ : cf31ConfVertex U (G.dst e) = aerial x.val i := by
    rw [ht]
    exact he₁
  have hp := cf31ConfEdge_radii_pos G e U
  rw [eU₀,eU₁] at hp
  let p := aerial x.val i
  let q := C.cf31EscapingAerialSource x.val i η
  have hz : 0 < p.2 := x.property.1 i
  have hx₀ : cfAffinePoint31 p.1 p.2 q = (x.val (.inr C.mark),η) :=
    cfAffine_restore_normalized31 p.1 p.2 hz.ne' _
  have hx₁ : cfAffinePoint31 p.1 p.2 ((0:ℝ),1) = p := by
    apply Prod.ext
    · change p.1+p.2*0 = _
      rw [mul_zero,add_zero]
    · change p.2*1 = _
      rw [mul_one]
  change cf31AerialPairPhase
      (cf31ForgetAerialOrbit G e (embed i) ht (Quotient.mk _ U)) = cf31HarmonicPairPhase q (0,1)
  rw [cf31ForgetAerialOrbit_phase,cf31OrbitEdgePhase_mk]
  calc
    cf31ConfEdgePhase G e U = cf31HarmonicPairPhase (x.val (.inr C.mark),η) p := by
      rw [cf31ConfEdgePhase,eU₀,eU₁]
    _ = cf31HarmonicPairPhase q (0,1) := by
      have pd : 0 < radius (cfAffinePoint31 p.1 p.2 q - cfAffinePoint31 p.1 p.2 (0,1)) := by
        rw [hx₀,hx₁]
        exact hp.1
      have pr : 0 < radius (bar (cfAffinePoint31 p.1 p.2 q) - cfAffinePoint31 p.1 p.2 (0,1)) := by
        rw [hx₀,hx₁]
        exact hp.2
      have h := cf31HarmonicPairPhase_affine_of_transformed_pos q (0,1) p.1 p.2 hz pd pr
      rwa [hx₀,hx₁] at h

#print axioms cf31EscapingAerialSource_at_zero
#print axioms cf31EscapingAerial_forget_pair
#print axioms cf31EscapingAerial_sameForgetPhase
end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
