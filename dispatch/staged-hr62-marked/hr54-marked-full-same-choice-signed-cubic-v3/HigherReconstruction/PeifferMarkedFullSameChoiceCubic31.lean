import HigherReconstruction.PeifferMarkedFullSameChoiceBinary31

/-! Three degree-zero inputs on the original quotient. The lifts are
the same crossed-extension Choice and the same signed binary primitive
already used in arity two. This is a cycle calculation, not an assertion
that a chosen higher Taylor map is defined. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined

open HHPrimitive HHBarMap.DGSide BarCoderivation
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

def markedFullChoiceSigma31 (a : W.words.fragment.H0) : W.Q :=
  W.i (c.σ a)

def markedFullChoiceMinusV31 (a b : W.words.fragment.H0) :
    ↥((full W).W (-1)) :=
  markedFullChoiceOddWordLift31 W (-(c.v a b))

theorem markedFullChoiceSigma_read31 (x : COS.H (full W) 0) :
    (markedFullUnary31 W c 0 x).val = markedFullChoiceSigma31 W c (fullH0 W x) := by
  have e : (markedFullZeroSection31 W c x).val =
      markedFullChoiceSigma31 W c (fullH0 W x) := rfl
  simpa only [markedFullUnary31,dif_pos rfl] using e

theorem markedFullChoiceMinusV_read31 (x y : COS.H (full W) 0) :
    markedFullSameChoiceF2AtZero31 W c x y =
      markedFullChoiceMinusV31 W c (fullH0 W x) (fullH0 W y) := rfl

theorem markedFullChoiceMinusV_project31 (a b : W.words.fragment.H0) :
    W.words.fragment.π (W.out1 (markedFullChoiceMinusV31 W c a b).val) = -(c.v a b) :=
  markedFullChoiceOddWordLift_project31 W _

private theorem markedFullChoiceSigma_grade31 (a : W.words.fragment.H0) :
    markedFullChoiceSigma31 W c a ∈ (full W).W 0 := by
  change W.i (c.σ a) ∈ W.signedPiece 0
  rw [W.signed_nonpos le_rfl]
  exact W.i_mem _

private theorem markedFullChoiceSigma_closed31 (a : W.words.fragment.H0) :
    W.d (markedFullChoiceSigma31 W c a) = 0 :=
  W.d_i _

/-- Pin the odd lift to the same raw quotient carrier as the even coefficient,
before forming a mixed degree product. -/
def markedFullChoiceMinusVVal31 (a b : W.words.fragment.H0) : W.Q :=
  (markedFullChoiceMinusV31 W c a b).val

theorem markedFullChoiceMinusV_d31 (a b : W.words.fragment.H0) :
    W.d (markedFullChoiceMinusVVal31 W c a b) =
      -(markedFullChoiceSigma31 W c a * markedFullChoiceSigma31 W c b -
        markedFullChoiceSigma31 W c (a*b)) := by
  have h : W.words.fragment.bd (c.v a b) =
      c.σ a * c.σ b - c.σ (a*b) := c.defect _ _
  change (full W).d (markedFullChoiceOddWordLift31 W (-(c.v a b))).val =
    -(W.i (c.σ a) * W.i (c.σ b) - W.i (c.σ (a*b)))
  rw [markedFullChoiceOddWordLift_d31,map_neg,map_neg,h,map_sub,map_mul]

def markedFullSameChoiceCubicRaw31 (a b t : W.words.fragment.H0) : W.Q :=
  markedFullChoiceSigma31 W c a * markedFullChoiceMinusVVal31 W c b t
    - markedFullChoiceMinusVVal31 W c (a*b) t
    + markedFullChoiceMinusVVal31 W c a (b*t)
    - markedFullChoiceMinusVVal31 W c a b * markedFullChoiceSigma31 W c t

private theorem markedFullSameChoiceCubic_grade31 (a b t : W.words.fragment.H0) :
    markedFullSameChoiceCubicRaw31 W c a b t ∈ (full W).W (-1) := by
  have l : markedFullChoiceSigma31 W c a * markedFullChoiceMinusVVal31 W c b t ∈
      (full W).W (-1) :=
    (full W).valid.product (markedFullChoiceSigma_grade31 W c a)
      (markedFullChoiceMinusV31 W c b t).property
  have r : markedFullChoiceMinusVVal31 W c a b * markedFullChoiceSigma31 W c t ∈
      (full W).W (-1) :=
    (full W).valid.product (markedFullChoiceMinusV31 W c a b).property
      (markedFullChoiceSigma_grade31 W c t)
  exact Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.sub_mem _ l (markedFullChoiceMinusV31 W c (a*b) t).property)
      (markedFullChoiceMinusV31 W c a (b*t)).property) r

private theorem markedFullSameChoiceCubic_cancel31
    {A B : Type u} [Semigroup A] [Ring B] (S : A → B) (a b t : A) :
    S a * (-(S b * S t - S (b*t))) -
         (-(S (a*b) * S t - S ((a*b)*t))) +
         (-(S a * S (b*t) - S (a*(b*t)))) -
         (-(S a * S b - S (a*b))) * S t = 0 := by
  rw [mul_neg, mul_sub, neg_mul, sub_mul]
  rw [mul_assoc (S a) (S b) (S t), mul_assoc a b t]
  abel

theorem markedFullSameChoiceCubic_d31 (a b t : W.words.fragment.H0) :
    (full W).d (markedFullSameChoiceCubicRaw31 W c a b t) = 0 := by
  have hl (x y z : W.words.fragment.H0) :
      W.d (markedFullChoiceSigma31 W c x * markedFullChoiceMinusVVal31 W c y z) =
        markedFullChoiceSigma31 W c x * W.d (markedFullChoiceMinusVVal31 W c y z) := by
    have h := (full W).valid.leibniz (markedFullChoiceSigma_grade31 W c x)
      (markedFullChoiceMinusV31 W c y z).val
    change W.d (markedFullChoiceSigma31 W c x * markedFullChoiceMinusVVal31 W c y z) =
      W.d (markedFullChoiceSigma31 W c x) * markedFullChoiceMinusVVal31 W c y z +
        koszulSign k 0 • (markedFullChoiceSigma31 W c x * W.d (markedFullChoiceMinusVVal31 W c y z)) at h
    rw [markedFullChoiceSigma_closed31,zero_mul,zero_add] at h
    simpa [koszulSign] using h
  have hr (x y z : W.words.fragment.H0) :
      W.d (markedFullChoiceMinusVVal31 W c x y * markedFullChoiceSigma31 W c z) =
        W.d (markedFullChoiceMinusVVal31 W c x y) * markedFullChoiceSigma31 W c z := by
    have h := (full W).valid.leibniz (markedFullChoiceMinusV31 W c x y).property
      (markedFullChoiceSigma31 W c z)
    change W.d (markedFullChoiceMinusVVal31 W c x y * markedFullChoiceSigma31 W c z) =
      W.d (markedFullChoiceMinusVVal31 W c x y) * markedFullChoiceSigma31 W c z +
        koszulSign k (-1) • (markedFullChoiceMinusVVal31 W c x y * W.d (markedFullChoiceSigma31 W c z)) at h
    rwa [markedFullChoiceSigma_closed31,mul_zero,smul_zero,add_zero] at h
  change W.d (markedFullSameChoiceCubicRaw31 W c a b t) = 0
  simp only [markedFullSameChoiceCubicRaw31, map_sub, map_add, hl, hr,
    markedFullChoiceMinusV_d31]
  exact markedFullSameChoiceCubic_cancel31 (markedFullChoiceSigma31 W c) a b t

def markedFullSameChoiceCubicCycle31 (a b t : W.words.fragment.H0) : MarkedFullCycle31 W (-1) :=
  ⟨markedFullSameChoiceCubicRaw31 W c a b t,
    ⟨markedFullSameChoiceCubic_grade31 W c a b t,markedFullSameChoiceCubic_d31 W c a b t⟩⟩

#print axioms markedFullChoiceSigma_read31
#print axioms markedFullChoiceMinusV_read31
#print axioms markedFullChoiceMinusV_project31
#print axioms markedFullChoiceMinusV_d31
#print axioms markedFullSameChoiceCubic_d31
#print axioms markedFullSameChoiceCubicCycle31
end HigherReconstruction.PeifferBar.Adjoined
