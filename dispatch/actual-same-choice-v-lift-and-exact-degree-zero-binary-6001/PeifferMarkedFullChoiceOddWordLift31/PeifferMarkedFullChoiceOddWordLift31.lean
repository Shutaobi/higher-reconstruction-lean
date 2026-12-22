import HigherReconstruction.PeifferMarkedFullQuotientUnary31

/-! The original balanced degree minus one is a quotient of the raw
one-h word space by actual two-h boundaries. Lift its existing labels
linearly, then use the original in1 into the same full quotient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

private theorem markedFullOddWordSplit_exists31 :
    ∃ r : W.words.fragment.D →ₗ[k] W.words.U,
      W.words.fragment.π.comp r = LinearMap.id :=
  W.words.fragment.π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.words.fragment.π_surjective)

def markedFullOddWordSplit31 : W.words.fragment.D →ₗ[k] W.words.U :=
  (markedFullOddWordSplit_exists31 W).choose

theorem markedFullOddWordSplit_read31 (z : W.words.fragment.D) :
    W.words.fragment.π (markedFullOddWordSplit31 W z) = z :=
  LinearMap.congr_fun (markedFullOddWordSplit_exists31 W).choose_spec z

def markedFullChoiceOddWordLift31 :
    W.words.fragment.D →ₗ[k] ↥((full W).W (-1)) :=
  (W.in1.comp (markedFullOddWordSplit31 W)).codRestrict _ (by
    intro z
    change W.in1 (markedFullOddWordSplit31 W z) ∈ W.signedPiece (-1)
    rw [W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)]
    exact W.mem_in1 _)

theorem markedFullChoiceOddWordLift_project31 (z : W.words.fragment.D) :
    W.words.fragment.π (W.out1 (markedFullChoiceOddWordLift31 W z).val) = z := by
  change W.words.fragment.π (W.out1 (W.in1 (markedFullOddWordSplit31 W z))) = z
  rw [W.out1_in1]
  exact markedFullOddWordSplit_read31 W z

theorem markedFullChoiceOddWordLift_d31 (z : W.words.fragment.D) :
    (full W).d (markedFullChoiceOddWordLift31 W z).val =
      W.i (W.words.fragment.bd z) := by
  let t : W.words.U := markedFullOddWordSplit31 W z
  have h : W.words.d₁ t = W.words.fragment.bd z :=
    (W.words.fragment.bd_π t).symm.trans
      (congrArg (fun v : W.words.fragment.D => W.words.fragment.bd v)
        (markedFullOddWordSplit_read31 W z))
  change W.d (W.in1 t) = W.i (W.words.fragment.bd z)
  exact (W.d_in1 t).trans (congrArg (fun a : Λ => W.i a) h)

#print axioms markedFullOddWordSplit_read31
#print axioms markedFullChoiceOddWordLift_project31
#print axioms markedFullChoiceOddWordLift_d31
end HigherReconstruction.PeifferBar.Adjoined
