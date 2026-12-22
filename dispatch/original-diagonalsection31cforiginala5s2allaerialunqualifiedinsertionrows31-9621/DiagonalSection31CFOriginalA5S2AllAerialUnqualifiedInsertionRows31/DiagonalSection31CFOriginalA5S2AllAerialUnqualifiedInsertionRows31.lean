import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInsertion31

/-! Literal inside point reads of the same graph-independent
original S₂ insertion. Each old aerial is evaluated in precisely
its original inner index, and each original retained real label at
its original ordered slot. No graph-clean assumption is involved,
and the formula works on both signs of the normal parameter. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

abbrev cf31A5OriginalUnqualifiedInnerAirIndex31 (i : Fin (b+1)) :
    Fin (F.aerials.card-1+1) :=
  Fin.cast (Nat.sub_add_cancel ha).symm ((cfActualRealFaceLabels31 F).ia.symm
    ⟨i,by rw [hAll]; exact Finset.mem_univ _⟩)

theorem cf31A5OriginalUnqualifiedInnerAirIndex_injective31 :
    Function.Injective (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll) := by
  intro i j hij
  have e := congrArg (Fin.cast (Nat.sub_add_cancel ha)) hij
  have e' : (cfActualRealFaceLabels31 F).ia.symm (⟨i,by rw [hAll]; exact Finset.mem_univ _⟩ : ↥F.aerials) =
      (cfActualRealFaceLabels31 F).ia.symm ⟨j,by rw [hAll]; exact Finset.mem_univ _⟩ := by
    apply Fin.ext
    exact congrArg Fin.val e
  exact congrArg Subtype.val ((cfActualRealFaceLabels31 F).ia.symm.injective e')

theorem cf31A5OriginalUnqualifiedParentAir_read31 (x : CF31A5InnerAmbient31 F) (r : ℝ)
    (i : Fin (b+1)) :
    cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x r (.inl i) =
      cfAffinePoint31 ((cfRealExactGroundMark31 F).val : ℝ) r
        (aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)) := by
  have hi : i ∈ F.aerials := by rw [hAll]; exact Finset.mem_univ _
  change inside F.aerials F.grounds (.inl i) at hi
  unfold cf31A5OriginalUnqualifiedParentPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_pos hi,Sum.elim_inl]
  rfl

theorem cf31A5OriginalUnqualifiedParentInsideGround_read31 (x : CF31A5InnerAmbient31 F) (r : ℝ)
    (i : Fin m) (hi : i ∈ F.grounds) :
    cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x r (.inr i) =
      ((cfRealExactGroundMark31 F).val + r*x (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩)),0) := by
  have hI : inside F.aerials F.grounds (.inr i) := hi
  unfold cf31A5OriginalUnqualifiedParentPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_pos hI,Sum.elim_inl]
  change cfAffinePoint31 ((cfRealExactGroundMark31 F).val : ℝ) r
    (x (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩)),0) = _
  simp only [cfAffinePoint31,mul_zero]

#print axioms cf31A5OriginalUnqualifiedInnerAirIndex_injective31
#print axioms cf31A5OriginalUnqualifiedParentAir_read31
#print axioms cf31A5OriginalUnqualifiedParentInsideGround_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
