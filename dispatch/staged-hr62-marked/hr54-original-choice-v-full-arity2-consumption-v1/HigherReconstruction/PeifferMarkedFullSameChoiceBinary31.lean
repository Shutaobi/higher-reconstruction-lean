import HigherReconstruction.PeifferMarkedFullChoiceOddWordLift31
import HigherReconstruction.PeifferMarkedFullQuotientBinaryTransfer31

/-! In arity two on H⁰ × H⁰, use the same Choice's projected
strictly-unital coefficient −v. Its lift and the all-grade chosen
F₂ have the same actual differential. Their difference is an original
degree −1 cycle, not asserted to be a boundary or equal to zero. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide BarCoderivation
open scoped TensorProduct
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

private theorem markedFullUnaryZeroVal31 (x : COS.H (full W) 0) :
    (markedFullUnary31 W c 0 x).val = W.i (c.σ (fullH0 W x)) := by
  have h : (markedFullZeroSection31 W c x).val = W.i (c.σ (fullH0 W x)) := rfl
  simpa only [markedFullUnary31, dif_pos rfl] using h

theorem markedFullSameChoiceH0Product_read31 (x y : COS.H (full W) 0) :
    fullH0 W (markedFullCohProduct31 W c (zero_add (0 : ℤ)) x y) =
      fullH0 W x * fullH0 W y := by
  let a : MarkedFullCycle31 W 0 := markedFullUnary31 W c 0 x
  let b : MarkedFullCycle31 W 0 := markedFullUnary31 W c 0 y
  have ha : aug W a.val = fullH0 W x :=
    (fullH0_mk W a).symm.trans (congrArg (fun z : COS.H (full W) 0 => fullH0 W z)
      (markedFullUnary_read31 W c 0 x))
  have hb : aug W b.val = fullH0 W y :=
    (fullH0_mk W b).symm.trans (congrArg (fun z : COS.H (full W) 0 => fullH0 W z)
      (markedFullUnary_read31 W c 0 y))
  rw [markedFullCohProduct_apply31]
  exact (fullH0_mk W (Periodic.product (A := full W) a b (zero_add (0 : ℤ)))).trans
    ((map_mul (aug W) a.val b.val).trans
      (congrArg₂ (fun p q : W.words.fragment.H0 => p * q) ha hb))

def markedFullSameChoiceF2AtZero31 (x y : COS.H (full W) 0) :
    ↥((full W).W (-1)) :=
  markedFullChoiceOddWordLift31 W (-(c.v (fullH0 W x) (fullH0 W y)))

theorem markedFullSameChoiceF2AtZero_project31 (x y : COS.H (full W) 0) :
    W.words.fragment.π (W.out1 (markedFullSameChoiceF2AtZero31 W c x y).val) =
      -(c.v (fullH0 W x) (fullH0 W y)) :=
  markedFullChoiceOddWordLift_project31 W _

private theorem markedFullSameChoiceF2AtZero_dLabels31 (x y : COS.H (full W) 0) :
    (full W).d (markedFullSameChoiceF2AtZero31 W c x y).val =
      -(W.i (c.σ (fullH0 W x)) * W.i (c.σ (fullH0 W y)) -
        W.i (c.σ (fullH0 W x * fullH0 W y))) := by
  have h : W.words.fragment.bd (c.v (fullH0 W x) (fullH0 W y)) =
      c.σ (fullH0 W x) * c.σ (fullH0 W y) - c.σ (fullH0 W x * fullH0 W y) :=
    c.defect _ _
  unfold markedFullSameChoiceF2AtZero31
  rw [markedFullChoiceOddWordLift_d31, map_neg, map_neg, h, map_sub, map_mul]

theorem markedFullSameChoiceF2AtZero_d_eq31 (x y : COS.H (full W) 0) :
    (full W).d (markedFullSameChoiceF2AtZero31 W c x y).val =
      (full W).d (markedFullSignedF2Tensor31 W c (zero_add (0 : ℤ)) (x ⊗ₜ[k] y)).val := by
  have hs : koszulSign k ((0 : ℤ)-1) = -(1:k) := by
    rw [show (0 : ℤ)-1 = -1 by decide, koszulSign, if_neg (by decide)]
  rw [markedFullSignedF2Tensor_d31, hs, neg_one_smul]
  simpa only [markedFullUnaryZeroVal31, markedFullSameChoiceH0Product_read31] using
    (markedFullSameChoiceF2AtZero_dLabels31 W c x y)

theorem markedFullSameChoiceF2AtZero_units31 (x y : COS.H (full W) 0) :
    markedFullSameChoiceF2AtZero31 W c (markedFullUnitClass31 W) y = 0 ∧
    markedFullSameChoiceF2AtZero31 W c x (markedFullUnitClass31 W) = 0 := by
  have hu : fullH0 W (markedFullUnitClass31 W) = 1 :=
    (markedFullCoeffCycle_class31 W 1).trans (map_one W.words.fragment.q)
  constructor
  · simp only [markedFullSameChoiceF2AtZero31, hu, c.normL, neg_zero, map_zero]
  · simp only [markedFullSameChoiceF2AtZero31, hu, c.normR, neg_zero, map_zero]

def markedFullSignedF2SameChoiceResidual31 (x y : COS.H (full W) 0) :
    MarkedFullCycle31 W (-1) := by
  let u := markedFullSignedF2Tensor31 W c (zero_add (0 : ℤ)) (x ⊗ₜ[k] y)
  let v := markedFullSameChoiceF2AtZero31 W c x y
  have hu : u.val ∈ (full W).W (-1) := u.property
  refine ⟨u.val - v.val, ⟨Submodule.sub_mem _ hu v.property, ?_⟩⟩
  change (full W).d (u.val - v.val) = 0
  rw [map_sub, sub_eq_zero]
  exact (markedFullSameChoiceF2AtZero_d_eq31 W c x y).symm

theorem markedFullSignedF2SameChoiceResidual_val31 (x y : COS.H (full W) 0) :
    (markedFullSignedF2SameChoiceResidual31 W c x y).val =
      (markedFullSignedF2Tensor31 W c (zero_add (0 : ℤ)) (x ⊗ₜ[k] y)).val -
        (markedFullSameChoiceF2AtZero31 W c x y).val := rfl

#print axioms markedFullSameChoiceH0Product_read31
#print axioms markedFullSameChoiceF2AtZero_project31
#print axioms markedFullSameChoiceF2AtZero_d_eq31
#print axioms markedFullSameChoiceF2AtZero_units31
#print axioms markedFullSignedF2SameChoiceResidual_val31
end HigherReconstruction.PeifferBar.Adjoined
