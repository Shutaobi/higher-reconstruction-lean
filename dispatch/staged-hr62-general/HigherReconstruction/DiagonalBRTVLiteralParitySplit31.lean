import HigherReconstruction.DiagonalBRTVOrdPart

/-! Coordinate projections onto the actual parity submodules in the
literal matrix model. All coordinates of the original shape are retained. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Shape
universe u
variable {B : Type u} [CommRing B] (S : Shape)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def partProject31 (a : ℤ) : (S.idx → B) →ₗ[B] S.part B a :=
  let m : (S.idx → B) →ₗ[B] (S.idx → B) :=
    { toFun := fun z j => if (a+S.w j)%2=0 then z j else 0
      map_add' := by
        intro x y
        funext j
        change (if (a+S.w j)%2=0 then x j+y j else 0) =
          (if (a+S.w j)%2=0 then x j else 0) + (if (a+S.w j)%2=0 then y j else 0)
        by_cases hi : (a+S.w j)%2=0
        · rw [if_pos hi,if_pos hi,if_pos hi]
        · rw [if_neg hi,if_neg hi,if_neg hi,add_zero]
      map_smul' := by
        intro r z
        funext j
        change (if (a+S.w j)%2=0 then r • z j else 0) =
          r • (if (a+S.w j)%2=0 then z j else 0)
        by_cases hi : (a+S.w j)%2=0
        · rw [if_pos hi,if_pos hi]
        · rw [if_neg hi,if_neg hi,smul_zero] }
  m.codRestrict _ (by
    intro z j hj
    have h : (a+S.w j)%2≠0 := by omega
    exact if_neg h)

theorem partProject_apply31 (a : ℤ) (z : S.idx → B) (j : S.idx) :
    (partProject31 S a z).val j = if (a+S.w j)%2=0 then z j else 0 := rfl

theorem partProject_self31 (a : ℤ) (z : S.part B a) :
    partProject31 S a z.val = z := by
  apply Subtype.ext
  funext j
  rw [partProject_apply31]
  by_cases hi : (a+S.w j)%2=0
  · exact if_pos hi
  · rw [if_neg hi]
    exact (z.property j (by omega)).symm

theorem partProject_cross31 (a c : ℤ) (hne : a%2≠c%2) (z : S.part B c) :
    partProject31 S a z.val = 0 := by
  apply Subtype.ext
  funext j
  change (partProject31 S a z.val).val j = 0
  rw [partProject_apply31]
  by_cases ha : (a+S.w j)%2=0
  · rw [if_pos ha]
    exact z.property j (by omega)
  · exact if_neg ha

theorem partProject_parity_sum31 (z : S.idx → B) :
    (partProject31 S 0 z).val + (partProject31 S (-1) z).val = z := by
  funext j
  rw [Pi.add_apply,partProject_apply31,partProject_apply31]
  by_cases hi : (0+S.w j)%2=0
  · have h : ((-1:ℤ)+S.w j)%2≠0 := by omega
    rw [if_pos hi,if_neg h,add_zero]
  · have h : ((-1:ℤ)+S.w j)%2=0 := by omega
    rw [if_neg hi,if_pos h,zero_add]

#print axioms partProject_apply31
#print axioms partProject_self31
#print axioms partProject_cross31
#print axioms partProject_parity_sum31
end HigherReconstruction.PointRecovery.Morita.Z2.Shape
end
