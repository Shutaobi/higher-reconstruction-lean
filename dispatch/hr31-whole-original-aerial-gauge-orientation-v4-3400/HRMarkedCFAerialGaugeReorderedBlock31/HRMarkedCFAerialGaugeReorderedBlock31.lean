import HigherReconstruction.HRMarkedCFAerialGaugePivotBlock31

/-! Complete actual triangular Jacobian in the original slots.
The pivot-dependent lower block is read from the actual jet, and is
not an independently provided comparison. The only complementary
diagonal entries are the reciprocal of the new pivot height. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 155000

local instance (i : Fin b) : Fintype (CFAerialPivotComplement31 (m:=m) i) :=
  inferInstanceAs (Fintype { j : Slot b m // ∀ r, j ≠ cfCFAerialPivotSlot31 i r })

local instance (i : Fin b) : DecidableEq (CFAerialPivotComplement31 (m:=m) i) := Classical.decEq _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cfCFAerialSwapSingleComplement_pivot31 (i : Fin b) (j : CFAerialPivotComplement31 (m:=m) i)
    (r : Fin 2) : (Pi.single j.val (1:K) : Chart K b m) (cfCFAerialPivotSlot31 i r) = 0 := by
  simp [Pi.single_apply,(j.property r).symm]

theorem cfCFAerialSwapGaugeMatrix_complement31 (i : Fin b) (x : OpenChart K b m)
    (c : CFAerialPivotComplement31 (m:=m) i) (j : Slot b m) :
    cfCFAerialSwapGaugeMatrix31 i x j c.val = (Pi.single c.val (1:K) : Chart K b m) j/x.val (.inl (i,true)) := by
  have h₀ : (Pi.single c.val (1:K) : Chart K b m) (.inl (i,false)) = 0 :=
    cfCFAerialSwapSingleComplement_pivot31 i c 0
  have h₁ : (Pi.single c.val (1:K) : Chart K b m) (.inl (i,true)) = 0 :=
    cfCFAerialSwapSingleComplement_pivot31 i c 1
  exact congrFun (cfCFAerialSwapGaugeDirection_offPivot31 i x (Pi.single c.val (1:K) : Chart K b m) h₀ h₁) j

def cfCFAerialSwapGaugeReordered31 (i : Fin b) (x : OpenChart K b m) :
    Matrix (Fin 2 ⊕ CFAerialPivotComplement31 (m:=m) i)
      (Fin 2 ⊕ CFAerialPivotComplement31 (m:=m) i) K :=
  (cfCFAerialSwapGaugeMatrix31 i x).submatrix (cfCFAerialPivotSplit31 i) (cfCFAerialPivotSplit31 i)

theorem cfCFAerialSwapGaugeReordered_block31 (i : Fin b) (x : OpenChart K b m) :
    cfCFAerialSwapGaugeReordered31 i x =
      Matrix.fromBlocks (cfCFAerialSwapPivotBlock31 (x.val (.inl (i,false))) (x.val (.inl (i,true)))) 0
        (Matrix.of fun (j : CFAerialPivotComplement31 (m:=m) i) (r : Fin 2) =>
          cfCFAerialSwapGaugeMatrix31 i x j.val (cfCFAerialPivotSlot31 i r))
        (Matrix.diagonal fun _ : CFAerialPivotComplement31 (m:=m) i => (x.val (.inl (i,true)))⁻¹) := by
  apply Matrix.ext
  intro j k
  rcases j with j|j <;> rcases k with k|k
  · exact cfCFAerialSwapGaugeMatrix_pivot31 i x j k
  · change cfCFAerialSwapGaugeMatrix31 i x (cfCFAerialPivotSlot31 i j) k.val = 0
    rw [cfCFAerialSwapGaugeMatrix_complement31,cfCFAerialSwapSingleComplement_pivot31,zero_div]
  · rfl
  · change cfCFAerialSwapGaugeMatrix31 i x j.val k.val =
      (Matrix.diagonal (fun _ : CFAerialPivotComplement31 (m:=m) i => (x.val (.inl (i,true)))⁻¹)) j k
    rw [cfCFAerialSwapGaugeMatrix_complement31]
    by_cases h : j=k
    · subst k
      simp [Pi.single_apply,one_div]
    · have hh : j.val ≠ k.val := fun e => h (Subtype.ext e)
      simp [Pi.single_apply,h,hh]

theorem cfCFAerialSwapGaugeMatrix_det31 (i : Fin b) (x : OpenChart K b m) :
    (cfCFAerialSwapGaugeMatrix31 i x).det =
      (1/x.val (.inl (i,true)))^3 *
        ((x.val (.inl (i,true)))⁻¹)^Fintype.card (CFAerialPivotComplement31 (m:=m) i) := by
  have e : (cfCFAerialSwapGaugeReordered31 i x).det = (cfCFAerialSwapGaugeMatrix31 i x).det := by
    rw [cfCFAerialSwapGaugeReordered31,Matrix.det_submatrix_equiv_self]
  rw [← e,cfCFAerialSwapGaugeReordered_block31,Matrix.det_fromBlocks_zero₁₂,
    cfCFAerialSwapPivotBlock_det31,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]

theorem cfCFAerialSwapGaugeMatrix_positive31 (i : Fin b) (x : OpenChart K b m) :
    0 < (cfCFAerialSwapGaugeMatrix31 i x).det := by
  have hv : 0 < x.val (.inl (i,true)) := x.property.1 i.succ
  rw [cfCFAerialSwapGaugeMatrix_det31]
  exact mul_pos (pow_pos (one_div_pos.mpr hv) 3) (pow_pos (inv_pos.mpr hv) _)

#print axioms cfCFAerialSwapGaugeReordered_block31
#print axioms cfCFAerialSwapGaugeMatrix_det31
#print axioms cfCFAerialSwapGaugeMatrix_positive31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
