import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31

/-! Clean real face with no collapsing aerials. On the original
consecutive pair, the very same near-parent insertion is (t,t+s),
not a replacement chart. The nonnegative collar parameter s is
recovered from those actual parent coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 140000

theorem cfRealFactorGroundPoint_noAerial31 {a m : ℕ} (B : Factor a m) (h : a=0)
    (x : B.X (K:=K)) (v : Fin m) :
    cfRealFactorPoint31 B x (.inr v) = ((v.val:K),0) := by
  cases B with
  | ground => rfl
  | graph G => omega

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)

def cfRealGroundCollarIndex31 (ha : F.aerials.card=0) (i : Fin 2) : Fin F.grounds.card :=
  Fin.cast ((cfRealFaceInnerGround_actual31 F h ha).1.symm) i

private theorem cfRealGroundFinCast_value31 {a b : ℕ} (e : a=b) (i : Fin a) :
    (Fin.cast e i).val = i.val := by
  cases e
  rfl

def cfRealGroundCollarLabel31 (ha : F.aerials.card=0) (i : Fin 2) : Fin m :=
  ((cfActualRealFaceLabels31 F).ig (cfRealGroundCollarIndex31 F h ha i)).val

theorem cfRealGroundCollarLabel_mem31 (ha : F.aerials.card=0) (i : Fin 2) :
    cfRealGroundCollarLabel31 F h ha i ∈ F.grounds :=
  ((cfActualRealFaceLabels31 F).ig (cfRealGroundCollarIndex31 F h ha i)).property

theorem cfRealActualInnerGroundTag31 (i : Fin F.grounds.card) :
    cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
        (.inr (((cfActualRealFaceLabels31 F).ig i).val)) = .inl (.inr i) := by
  have w : inside F.aerials F.grounds (.inr (((cfActualRealFaceLabels31 F).ig i).val)) :=
    ((cfActualRealFaceLabels31 F).ig i).property
  rw [cfRealInsertionTag31,dif_pos w]
  change Sum.inl (Sum.inr ((cfActualRealFaceLabels31 F).ig.symm
    ((cfActualRealFaceLabels31 F).ig i))) = Sum.inl (Sum.inr i)
  rw [Equiv.symm_apply_apply]

theorem cfRealGroundCollarLabel_rank31 (ha : F.aerials.card=0) (i : Fin 2) :
    (cfRealGroundCollarLabel31 F h ha i).val = F.before+i.val := by
  have hcard : F.grounds.card=2 := (cfRealFaceInnerGround_actual31 F h ha).1
  have h0 : F.before ≤ (cfRealGroundCollarLabel31 F h ha 0).val ∧
      (cfRealGroundCollarLabel31 F h ha 0).val < F.before+2 := by
    simpa only [hcard] using
      (F.interval _).mp (cfRealGroundCollarLabel_mem31 F h ha 0)
  have h1 : F.before ≤ (cfRealGroundCollarLabel31 F h ha 1).val ∧
      (cfRealGroundCollarLabel31 F h ha 1).val < F.before+2 := by
    simpa only [hcard] using
      (F.interval _).mp (cfRealGroundCollarLabel_mem31 F h ha 1)
  have e : cfRealGroundCollarIndex31 F h ha 0 < cfRealGroundCollarIndex31 F h ha 1 := by
    change (0:ℕ) < 1
    decide
  have less : (cfRealGroundCollarLabel31 F h ha 0).val <
      (cfRealGroundCollarLabel31 F h ha 1).val :=
    (cfActualRealFaceLabels31 F).inner_order e
  fin_cases i
  · change (cfRealGroundCollarLabel31 F h ha 0).val = F.before + 0
    omega
  · change (cfRealGroundCollarLabel31 F h ha 1).val = F.before + 1
    omega

variable (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealGroundCollarPoint31 (ha : F.aerials.card=0) (s : K) (i : Fin 2) :
    (cfRealNearParentPoint31 F h x y s (.inr (cfRealGroundCollarLabel31 F h ha i))).1 =
      cfRealNearCenter31 F h y + s*(i.val:K) := by
  rw [cfRealNearParentGround_inner31 F h x y s _ (cfRealGroundCollarLabel_mem31 F h ha i)]
  change cfRealNearCenter31 F h y + s *
    (cfRealFactorPoint31 (cfRealNearInner31 F h) x (.inr ((cfActualRealFaceLabels31 F).ig.symm
      ((cfActualRealFaceLabels31 F).ig (cfRealGroundCollarIndex31 F h ha i))))).1 = _
  simp only [Equiv.symm_apply_apply,cfRealFactorGroundPoint_noAerial31 _ ha,
    cfRealGroundCollarIndex31,cfRealGroundFinCast_value31]

theorem cfRealGroundCollarScale31 (ha : F.aerials.card=0) (s : K) :
    (cfRealNearParentPoint31 F h x y s (.inr (cfRealGroundCollarLabel31 F h ha 1))).1 -
    (cfRealNearParentPoint31 F h x y s (.inr (cfRealGroundCollarLabel31 F h ha 0))).1 = s := by
  rw [cfRealGroundCollarPoint31 F h x y ha s 1,cfRealGroundCollarPoint31 F h x y ha s 0]
  have h0 : (0 : Fin 2).val = 0 := by decide
  have h1 : (1 : Fin 2).val = 1 := by decide
  simp only [h1,h0,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,add_zero,add_sub_cancel_left]

#print axioms cfRealFactorGroundPoint_noAerial31
#print axioms cfRealActualInnerGroundTag31
#print axioms cfRealGroundCollarLabel_rank31
#print axioms cfRealGroundCollarPoint31
#print axioms cfRealGroundCollarScale31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
