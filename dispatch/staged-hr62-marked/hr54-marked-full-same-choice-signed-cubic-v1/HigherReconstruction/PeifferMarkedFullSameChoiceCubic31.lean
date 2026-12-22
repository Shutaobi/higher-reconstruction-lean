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
    (full W).d (markedFullChoiceSigma31 W c a) = 0 :=
  W.d_i _

theorem markedFullChoiceMinusV_d31 (a b : W.words.fragment.H0) :
    (full W).d (markedFullChoiceMinusV31 W c a b).val =
      -(markedFullChoiceSigma31 W c a * markedFullChoiceSigma31 W c b -
        markedFullChoiceSigma31 W c (a*b)) := by
  change (full W).d (markedFullChoiceOddWordLift31 W (-(c.v a b))).val = _
  rw [markedFullChoiceOddWordLift_d31,map_neg,map_neg,c.defect,map_sub,map_mul]
  rfl

def markedFullSameChoiceCubicRaw31 (a b t : W.words.fragment.H0) : W.Q :=
  markedFullChoiceSigma31 W c a * (markedFullChoiceMinusV31 W c b t).val
    - (markedFullChoiceMinusV31 W c (a*b) t).val
    + (markedFullChoiceMinusV31 W c a (b*t)).val
    - (markedFullChoiceMinusV31 W c a b).val * markedFullChoiceSigma31 W c t

private theorem markedFullSameChoiceCubic_grade31 (a b t : W.words.fragment.H0) :
    markedFullSameChoiceCubicRaw31 W c a b t ∈ (full W).W (-1) := by
  have l := (full W).valid.product (markedFullChoiceSigma_grade31 W c a)
    (markedFullChoiceMinusV31 W c b t).property
  have r := (full W).valid.product (markedFullChoiceMinusV31 W c a b).property
    (markedFullChoiceSigma_grade31 W c t)
  exact Submodule.sub_mem _
    ((Submodule.add_mem _ (Submodule.sub_mem _ l (markedFullChoiceMinusV31 W c (a*b) t).property))
      (markedFullChoiceMinusV31 W c a (b*t)).property) r

theorem markedFullSameChoiceCubic_d31 (a b t : W.words.fragment.H0) :
    (full W).d (markedFullSameChoiceCubicRaw31 W c a b t) = 0 := by
  have hl (x y z : W.words.fragment.H0) :
      (full W).d (markedFullChoiceSigma31 W c x * (markedFullChoiceMinusV31 W c y z).val) =
        markedFullChoiceSigma31 W c x * (full W).d (markedFullChoiceMinusV31 W c y z).val := by
    have h := (full W).valid.leibniz (markedFullChoiceSigma_grade31 W c x)
      (markedFullChoiceMinusV31 W c y z).val
    rw [markedFullChoiceSigma_closed31,zero_mul,zero_add] at h
    simpa [koszulSign] using h
  have hr (x y z : W.words.fragment.H0) :
      (full W).d ((markedFullChoiceMinusV31 W c x y).val * markedFullChoiceSigma31 W c z) =
        (full W).d (markedFullChoiceMinusV31 W c x y).val * markedFullChoiceSigma31 W c z := by
    have h := (full W).valid.leibniz (markedFullChoiceMinusV31 W c x y).property
      (markedFullChoiceSigma31 W c z)
    rwa [markedFullChoiceSigma_closed31,mul_zero,smul_zero,add_zero] at h
  simp only [markedFullSameChoiceCubicRaw31,map_sub,map_add,hl,hr,markedFullChoiceMinusV_d31,
    mul_neg,neg_mul,mul_sub,sub_mul,mul_assoc]
  abel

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
