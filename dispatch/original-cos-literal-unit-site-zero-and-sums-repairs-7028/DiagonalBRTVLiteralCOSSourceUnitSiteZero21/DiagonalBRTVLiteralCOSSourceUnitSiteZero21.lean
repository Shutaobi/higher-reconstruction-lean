import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBoundaryCancel21

/-! An untouched chosen unit survives in each basis word of an inserted
coefficient vector. The original normalized block relation then kills
the whole finite-support term, not merely one selected summand. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem projectedCobOneBlock_high21 (w : List (Sigma J)) (hu : u ∈ w)
    (hn : 2 ≤ w.length) : projectedCobOneBlock21 (k:=k) u w = 0 := by
  have hw : w ≠ [] := by
    intro e
    subst w
    simp at hn
  exact (projectedCobOneBlock_nonempty21 (k:=k) u w hw).trans
    (normalizedBlock_high21 u ⟨w,hw⟩ hu hn)

theorem cosRetainedUnitGraft_zero21 (l r : List (Sigma J)) (hu : u ∈ l++r)
    (z : Letters k (Sigma J)) :
    projectedCobOneBlockLinear21 (k:=k) u (word l * letter z * word r) = 0 := by
  let F : Letters k (Sigma J) →ₗ[k] NormalizedBlockAlgebra21 k u :=
    (projectedCobOneBlockLinear21 (k:=k) u).comp
      ((BarMarked.rightMul (word r)).comp ((BarMarked.leftMul (word l)).comp letter))
  have e : F = 0 := by
    apply Finsupp.lhom_ext
    intro a t
    have ha : u ∈ ((l++[a])++r) := by
      rcases List.mem_append.mp hu with hl | hr
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hl)))
      · exact List.mem_append.mpr (Or.inr hr)
    have hn : 2 ≤ ((l++[a])++r).length := by
      cases l with
      | nil =>
        cases r with
        | nil => simp at hu
        | cons b r =>
          simp only [List.length_append,List.length_cons,List.length_nil]
          omega
      | cons b l =>
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
    have h₁ : F (Finsupp.single a (1:k)) = 0 := by
      change projectedCobOneBlockLinear21 (k:=k) u
        (word l * letter (Finsupp.single a (1:k)) * word r) = 0
      rw [letter_single,one_smul,← word_append,← word_append,projectedCobOneBlockLinear_word21]
      exact projectedCobOneBlock_high21 u _ ha hn
    have h₂ : Finsupp.single a t = t • Finsupp.single a (1:k) := by
      rw [Finsupp.smul_single',mul_one]
    rw [h₂,map_smul,h₁,smul_zero,LinearMap.zero_apply]
  exact LinearMap.congr_fun e z

theorem cosOutsideUnitInsertion_zero21 (m : Ops k (Sigma J))
    (l c r : List (Sigma J)) (hu : u ∈ l++r) :
    projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m (l,c,r)) = 0 := by
  rw [insertAt,map_smul,cosRetainedUnitGraft_zero21 u l r hu (m c),smul_zero]

theorem cosNonBinaryUnitInsertion_zero21 {m : Ops k (Sigma J)}
    (st : StrictMinimal (susp J) u m) (l c r : List (Sigma J))
    (hu : u ∈ c) (hn : c.length ≠ 2) :
    insertAt (susp J) m (l,c,r) = 0 := by
  have h : m c = 0 := st.vanish c ⟨(),hu⟩ hn
  rw [insertAt,h]
  simp

theorem cosSplitWithUnitLeft_zero21 (l r : List (Sigma J)) (hu : u ∈ l) (hn : 2 ≤ l.length) :
    normalizedBlockMk21 (k:=k) u (bareCobSplit21 k l r) = 0 := by
  rw [projectedCobSplit_read21,projectedCobOneBlock_high21 u l hu hn,zero_mul,smul_zero]

theorem cosSplitWithUnitRight_zero21 (l r : List (Sigma J)) (hu : u ∈ r) (hn : 2 ≤ r.length) :
    normalizedBlockMk21 (k:=k) u (bareCobSplit21 k l r) = 0 := by
  rw [projectedCobSplit_read21,projectedCobOneBlock_high21 u r hu hn,mul_zero,smul_zero]

#print axioms cosRetainedUnitGraft_zero21
#print axioms cosOutsideUnitInsertion_zero21
#print axioms cosNonBinaryUnitInsertion_zero21
#print axioms cosSplitWithUnitLeft_zero21
#print axioms cosSplitWithUnitRight_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
