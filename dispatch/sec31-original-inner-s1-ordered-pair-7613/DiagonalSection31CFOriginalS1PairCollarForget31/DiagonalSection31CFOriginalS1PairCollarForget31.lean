import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import HigherReconstruction.DiagonalAngularFaceTwoDomain

/-! The actual S₁ chart with two aerial labels and the unchanged ordered
ground positions.  The retained ordered pair is read through the very
same raw forgetting map and orbit map, before invoking its face limit.
Both directions are recorded by their original labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.TwoAerial
variable {m : ℕ}

theorem cf31OriginalPairCollar_open {r : ℝ} (hr : 0 < r)
    (u : ℝ × ℝ) (hu : radius u = 1) (hheight : 0 < 1+r*u.2)
    (g : Fin m → ℝ) (hg : StrictMono g) :
    ∃ X : OpenChart ℝ 1 m, X.val = chart r u.1 u.2 g :=
  open_chart hr.ne' hu hheight g hg

private theorem cf31PairCollar_restoreAir (X : OpenChart ℝ 1 m) (i : Fin 2) :
    (cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X).air i = aerial X.val i := by
  change cfAffinePoint31 0 1 (aerial X.val i) = _
  apply Prod.ext
  · change (0:ℝ)+1*(aerial X.val i).1 = _
    rw [one_mul,zero_add]
  · change (1:ℝ)*(aerial X.val i).2 = _
    rw [one_mul]

theorem cf31OriginalPairCollar_rawOrdered (r : ℝ) (u : ℝ × ℝ) (g : Fin m → ℝ)
    (X : OpenChart ℝ 1 m) (hX : X.val = chart r u.1 u.2 g)
    (G : Graph 1 m) (e : Slot 1 m) (i j : Fin 2)
    (hs : G.src e = i) (ht : G.dst e = Sum.inl j) :
    let U := cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X
    let B := cf31ForgetAerialConfig G e j ht U
    let pair : Fin 2 → ℝ × ℝ := Fin.cases ((0:ℝ),1) (fun _ : Fin 1 => (r*u.1,1+r*u.2))
    (B.air (0:Fin 2), B.air (1:Fin 2)) = (pair i,pair j) := by
  dsimp only
  have hlo (t : Fin 2) :
      aerial (chart r u.1 u.2 g) t =
        Fin.cases ((0:ℝ),1) (fun _ : Fin 1 => (r*u.1,1+r*u.2)) t := by
    fin_cases t <;> rfl
  apply Prod.ext
  · change (cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X).air (G.src e) = _
    rw [hs,cf31PairCollar_restoreAir,hX,hlo]
  · change (cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X).air j = _
    rw [cf31PairCollar_restoreAir,hX,hlo]

theorem cf31OriginalPairCollar_sameForgetPhase (r : ℝ) (u : ℝ × ℝ) (g : Fin m → ℝ)
    (X : OpenChart ℝ 1 m) (hX : X.val = chart r u.1 u.2 g)
    (G : Graph 1 m) (e : Slot 1 m) (i j : Fin 2)
    (hs : G.src e = i) (ht : G.dst e = Sum.inl j) :
    let pair : Fin 2 → ℝ × ℝ := Fin.cases ((0:ℝ),1) (fun _ : Fin 1 => (r*u.1,1+r*u.2))
    cf31AerialPairPhase
      (cf31ForgetAerialOrbit G e j ht
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=1) (m:=m)).symm X)) =
      cf31HarmonicPairPhase (pair i) (pair j) := by
  let U := cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ X
  let B := cf31ForgetAerialConfig G e j ht U
  let pair : Fin 2 → ℝ × ℝ := Fin.cases ((0:ℝ),1) (fun _ : Fin 1 => (r*u.1,1+r*u.2))
  have hB : (B.air (0:Fin 2),B.air (1:Fin 2)) = (pair i,pair j) :=
    cf31OriginalPairCollar_rawOrdered r u g X hX G e i j hs ht
  have e₁ : U.air (G.src e) = pair i := congrArg Prod.fst hB
  have e₂ : cf31ConfVertex U (G.dst e) = pair j := by
    rw [ht]
    exact congrArg Prod.snd hB
  change cf31AerialPairPhase (cf31ForgetAerialOrbit G e j ht (Quotient.mk _ U)) =
    cf31HarmonicPairPhase (pair i) (pair j)
  rw [cf31ForgetAerialOrbit_phase,cf31OrbitEdgePhase_mk,cf31ConfEdgePhase,e₁,e₂]

#print axioms cf31OriginalPairCollar_open
#print axioms cf31OriginalPairCollar_rawOrdered
#print axioms cf31OriginalPairCollar_sameForgetPhase
end Star.TwoAerial
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
