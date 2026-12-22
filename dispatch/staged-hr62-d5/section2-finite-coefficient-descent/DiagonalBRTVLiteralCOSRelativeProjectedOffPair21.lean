import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralImage21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawOrderedPairDifferential21

/-! The exact off relation on every two-letter block, independent of the
general off-insertion and split pipeline. The literal binary operation
vanishes because the old middle vertices do not match; the original
signed product is killed by ordinary orthogonality in the very same μ. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeOldPair_path_iff21 (a b : S.labels.Label) :
    (∃ i j, S.matrixIncidence.Path i j [a,b]) ↔
      S.matrixIncidence.target a = S.matrixIncidence.source b := by
  constructor
  · rintro ⟨i,j,p⟩
    cases p with
    | cons ha ht p =>
      cases p with
      | cons hs hb p => exact ht.trans hs.symm
  · intro e
    exact ⟨_,_,.cons rfl rfl (.cons e.symm rfl (.nil _))⟩

variable (K : Type) [Field K]

private theorem relativeNormalOldSingleton_endpoints21 (a : S.labels.Label) :
    let μ := relativeNormalBlockMk21 S K
    let A := μ (bareCobOneBlock21 K [relativeRawLabelEquiv21 S a])
    μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S (S.matrixIncidence.source a)]) * A = A ∧
      A * μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S (S.matrixIncidence.target a)]) = A := by
  let b : NonemptyBlock21 (relativeRawDegreeIndex21 S) :=
    ⟨[relativeRawLabelEquiv21 S a], List.cons_ne_nil _ _⟩
  have hb : bareCobOneBlock21 K [relativeRawLabelEquiv21 S a] = bareBlock21 K b := by
    rw [bareCobOneBlock21,dif_neg (List.cons_ne_nil _ _)]
  have p : S.matrixIncidence.Path (S.matrixIncidence.source a) (S.matrixIncidence.target a)
      (relativeOldBlock21 S b) := by
    change S.matrixIncidence.Path (S.matrixIncidence.source a) (S.matrixIncidence.target a)
      [(relativeRawLabelEquiv21 S).symm (relativeRawLabelEquiv21 S a)]
    rw [Equiv.symm_apply_apply]
    exact .cons rfl rfl (.nil _)
  have q := relativeNormalIntegralImage_onPath21 S K p
  dsimp only at q ⊢
  rw [hb]
  exact q.2

theorem relativeNormalOldSingleton_badMiddleProduct21 (a b : S.labels.Label)
    (h : S.matrixIncidence.target a ≠ S.matrixIncidence.source b) :
    relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawLabelEquiv21 S a] *
      bareCobOneBlock21 K [relativeRawLabelEquiv21 S b]) = 0 := by
  let μ := relativeNormalBlockMk21 S K
  let A := μ (bareCobOneBlock21 K [relativeRawLabelEquiv21 S a])
  let B := μ (bareCobOneBlock21 K [relativeRawLabelEquiv21 S b])
  let v (i : Slot.{0}) := μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])
  let i := S.matrixIncidence.target a
  let j := S.matrixIncidence.source b
  have ha : A * v i = A := (relativeNormalOldSingleton_endpoints21 S K a).2
  have hb : v j * B = B := (relativeNormalOldSingleton_endpoints21 S K b).1
  have hv : v i * v j = 0 := by
    change μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) *
      μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) = 0
    rw [← map_mul]
    exact (relativeNormalBlockMk_rel21 S K (.orthogonal i j h)).trans (map_zero μ)
  rw [map_mul]
  change A*B = 0
  calc
    _ = (A * v i) * (v j * B) :=
      congrArg₂ (fun x y : RelativeNormalBlockAlgebra21 S K => x*y) ha.symm hb.symm
    _ = A * ((v i * v j) * B) := by simp only [mul_assoc]
    _ = 0 := by rw [hv,zero_mul,mul_zero]

theorem relativeRawOps_pair_badMiddle21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (a b : S.labels.Label) (h : S.matrixIncidence.target a ≠ S.matrixIncidence.source b) :
    relativeRawOps21 S m [relativeRawLabelEquiv21 S a,relativeRawLabelEquiv21 S b] = 0 := by
  have hoff : ¬ ∃ i j, S.matrixIncidence.Path i j [a,b] :=
    fun p => h ((relativeOldPair_path_iff21 S a b).mp p)
  change Finsupp.mapDomain (relativeRawLabelEquiv21 S)
    (m ([relativeRawLabelEquiv21 S a,relativeRawLabelEquiv21 S b].map (relativeRawLabelEquiv21 S).symm)) = 0
  simp only [List.map_cons,List.map_nil,Equiv.symm_apply_apply]
  rw [st.off [a,b] hoff,Finsupp.mapDomain_zero]

theorem relativeProjectedRawD_badMiddlePair21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (a b : S.labels.Label) (h : S.matrixIncidence.target a ≠ S.matrixIncidence.source b) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K [relativeRawLabelEquiv21 S a,relativeRawLabelEquiv21 S b])) = 0 := by
  have hB : bareCobOneBlockLinear21 K
      (letter (relativeRawOps21 S m [relativeRawLabelEquiv21 S a,relativeRawLabelEquiv21 S b])) = 0 := by
    rw [relativeRawOps_pair_badMiddle21 S K st a b h,map_zero,map_zero]
  rw [rawCobOrderedPairDifferential21 _ _ _
    (relativeRawOps_unary21 S st _) (relativeRawOps_unary21 S st _),hB,map_sub,map_zero,map_smul,
    relativeNormalOldSingleton_badMiddleProduct21 S K a b h,smul_zero,sub_self]

theorem relativeProjectedRawD_offPairBlock21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (l r : Sigma (relativeRawDegreeIndex21 S))
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j ([l,r].map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareBlock21 K ⟨[l,r],List.cons_ne_nil _ _⟩)) = 0 := by
  let a := (relativeRawLabelEquiv21 S).symm l
  let b := (relativeRawLabelEquiv21 S).symm r
  have ht : S.matrixIncidence.target a ≠ S.matrixIncidence.source b := by
    intro e
    exact h ((relativeOldPair_path_iff21 S a b).mpr e)
  have hb : bareCobOneBlock21 K [l,r] = bareBlock21 K ⟨[l,r],List.cons_ne_nil _ _⟩ := by
    rw [bareCobOneBlock21,dif_neg (List.cons_ne_nil _ _)]
  rw [← hb]
  simpa only [a,b,Equiv.apply_symm_apply] using relativeProjectedRawD_badMiddlePair21 S K st a b ht

#print axioms relativeOldPair_path_iff21
#print axioms relativeNormalOldSingleton_badMiddleProduct21
#print axioms relativeRawOps_pair_badMiddle21
#print axioms relativeProjectedRawD_badMiddlePair21
#print axioms relativeProjectedRawD_offPairBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
