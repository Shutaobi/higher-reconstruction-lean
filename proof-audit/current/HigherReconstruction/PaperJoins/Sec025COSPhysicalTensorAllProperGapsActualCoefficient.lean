import HigherReconstruction.PaperJoins.Sec025COSAllShapesGenuinePositivePathBasis
import Mathlib.Data.List.Nodup

/-! A coefficient of the positive tensor deconcatenation is the input
coefficient at the concatenation of the two *physical* tensor basis
tuples. Concatenation below is recursion on the actual tensor slots,
not transport of a native coproduct. There are no empty output factors. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation
open scoped Classical
variable {A O : Type}

abbrev actualCOSShapeWord21 (H : Incidence A O) (g : A → ℤ) {i j : O}
    (z : ActualCOSIndexedTensorBasis21 H g i j) : List A :=
  (actualCOSIndexedTensorBasisEquiv21 H g i j z).val

private def putSlot21 (H : Incidence A O) (g : A → ℤ) (i t : O) (n : ℤ)
    (a : PhysicalSourceSlot21 H g i t n) {j : O} :
    ActualCOSIndexedTensorBasis21 H g t j → ActualCOSIndexedTensorBasis21 H g i j
  | ⟨⟨((b,q),s),e⟩,y⟩ => ⟨⟨((t,n),(b,q)::s),e⟩,(a,y)⟩

private theorem putSlot_word21 (H : Incidence A O) (g : A → ℤ) (i t : O) (n : ℤ)
    (a : PhysicalSourceSlot21 H g i t n) {j : O} (y : ActualCOSIndexedTensorBasis21 H g t j) :
    actualCOSShapeWord21 H g (putSlot21 H g i t n a y) = a.val.val :: actualCOSShapeWord21 H g y := by
  rcases y with ⟨⟨⟨⟨b,q⟩,s⟩,e⟩,x⟩
  rfl

private def joinTuple21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i t : O) (n : ℤ) (s : List (O×ℤ)), physicalChainTuple21 H g i t n s →
      ∀ j : O, ActualCOSIndexedTensorBasis21 H g (physicalChainEnd21 t s) j → ActualCOSIndexedTensorBasis21 H g i j
  | i,t,n,[],a,_,y => putSlot21 H g i t n a y
  | i,t,n,(v,q)::s,z,j,y => putSlot21 H g i t n z.1 (joinTuple21 H g t v q s z.2 j y)

private theorem joinTuple_word21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i t : O) (n : ℤ) (s : List (O×ℤ)) (z : physicalChainTuple21 H g i t n s)
      (j : O) (y : ActualCOSIndexedTensorBasis21 H g (physicalChainEnd21 t s) j),
      actualCOSShapeWord21 H g (joinTuple21 H g i t n s z j y) =
        physicalChainWord21 H g i t n s z ++ actualCOSShapeWord21 H g y
  | i,t,n,[],a,_,y => putSlot_word21 H g i t n a y
  | i,t,n,(v,q)::s,z,j,y => by
    change actualCOSShapeWord21 H g (putSlot21 H g i t n z.1 (joinTuple21 H g t v q s z.2 j y)) =
      z.1.val.val :: (physicalChainWord21 H g t v q s z.2 ++ actualCOSShapeWord21 H g y)
    rw [putSlot_word21,joinTuple_word21 H g t v q s z.2 j y]
    rfl

def actualCOSJoinPhysicalTuples21 (H : Incidence A O) (g : A → ℤ) {i t j : O}
    (l : ActualCOSIndexedTensorBasis21 H g i t) (r : ActualCOSIndexedTensorBasis21 H g t j) :
    ActualCOSIndexedTensorBasis21 H g i j := by
  rcases l with ⟨⟨⟨⟨v,n⟩,s⟩,e⟩,z⟩
  subst t
  exact joinTuple21 H g i v n s z j r

theorem actualCOSJoinPhysicalTuples_word21 (H : Incidence A O) (g : A → ℤ) {i t j : O}
    (l : ActualCOSIndexedTensorBasis21 H g i t) (r : ActualCOSIndexedTensorBasis21 H g t j) :
    actualCOSShapeWord21 H g (actualCOSJoinPhysicalTuples21 H g l r) =
      actualCOSShapeWord21 H g l ++ actualCOSShapeWord21 H g r := by
  rcases l with ⟨⟨⟨⟨v,n⟩,s⟩,e⟩,z⟩
  subst t
  exact joinTuple_word21 H g i v n s z j r

-- count_eq_one_of_mem in Mathlib 4.24 freezes the BEq induced by
-- DecidableEq; the concrete split count uses the lawful pair BEq.
private theorem countOnceLawful21 {α : Type*} [BEq α] [LawfulBEq α]
    {a : α} {l : List α} (d : l.Nodup) (h : a ∈ l) : l.count a = 1 := by
  have lo : 1 ≤ l.count a := List.one_le_count_iff.mpr h
  have hi : ¬ 2 ≤ l.count a := fun e =>
    (List.nodup_iff_sublist.mp d a) (List.replicate_sublist_iff.mpr e)
  omega

/-- Genuine deconcatenation coefficient, counted with multiplicity on
the native side. The two positive outputs cannot be endpoint cuts. -/
theorem actualCOSPhysicalDeconcat_coefficient21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    {i t j : O} (z : ActualCOSIndexedTensorBasis21 H g i j)
    (l : ActualCOSIndexedTensorBasis21 H g i t) (r : ActualCOSIndexedTensorBasis21 H g t j) :
    (Finsupp.single z (1:k)) (actualCOSJoinPhysicalTuples21 H g l r) =
      (((splits (actualCOSShapeWord21 H g z)).count (actualCOSShapeWord21 H g l,actualCOSShapeWord21 H g r) : ℕ) : k) := by
  have key : actualCOSJoinPhysicalTuples21 H g l r = z ↔
      (actualCOSShapeWord21 H g l,actualCOSShapeWord21 H g r) ∈ splits (actualCOSShapeWord21 H g z) := by
    constructor
    · intro e
      exact mem_splits.mpr ((actualCOSJoinPhysicalTuples_word21 H g l r).symm.trans
        (congrArg (actualCOSShapeWord21 H g) e))
    · intro p
      apply (actualCOSIndexedTensorBasisEquiv21 H g i j).injective
      exact Subtype.ext ((actualCOSJoinPhysicalTuples_word21 H g l r).trans (mem_splits.mp p))
  by_cases p : (actualCOSShapeWord21 H g l,actualCOSShapeWord21 H g r) ∈ splits (actualCOSShapeWord21 H g z)
  · rw [key.mpr p,Finsupp.single_eq_same]
    have hc : (splits (actualCOSShapeWord21 H g z)).count
        (actualCOSShapeWord21 H g l,actualCOSShapeWord21 H g r) = 1 :=
      countOnceLawful21 (splits_nodup _) p
    simpa only [Nat.cast_one] using (congrArg (fun n : ℕ => (n:k)) hc).symm
  · rw [Finsupp.single_eq_of_ne (mt key.mp p),List.count_eq_zero_of_not_mem p,Nat.cast_zero]

private theorem eachShapeMark21 (H : Incidence A O) (g : A → ℤ) {i j : O} (z : ActualCOSIndexedTensorBasis21 H g i j) :
    (actualCOSShapeWord21 H g z).map (fun a => (H.target a,g a+1)) = z.1.val.1 :: z.1.val.2 := by
  simpa only [Equiv.symm_apply_apply] using
    (actualCOSIndexedInverse_recoversEveryMark21 H g i j (actualCOSIndexedTensorBasisEquiv21 H g i j z))

/-- Every strict gap, even between repeated arrows, is realized in the
actual middle Hom. Both degree/object layouts are the literal sublayouts. -/
theorem actualCOSPhysicalDeconcat_eachGap21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    {i j : O} (z : ActualCOSIndexedTensorBasis21 H g i j) (b : ℕ)
    (hb : 0 < b) (hn : b < (actualCOSShapeWord21 H g z).length) :
    ∃ (t : O) (l : ActualCOSIndexedTensorBasis21 H g i t) (r : ActualCOSIndexedTensorBasis21 H g t j),
      actualCOSShapeWord21 H g l = (actualCOSShapeWord21 H g z).take b ∧
      actualCOSShapeWord21 H g r = (actualCOSShapeWord21 H g z).drop b ∧
      l.1.val.1 :: l.1.val.2 = (z.1.val.1 :: z.1.val.2).take b ∧
      r.1.val.1 :: r.1.val.2 = (z.1.val.1 :: z.1.val.2).drop b ∧
      (Finsupp.single z (1:k)) (actualCOSJoinPhysicalTuples21 H g l r) = 1 := by
  let w := actualCOSIndexedTensorBasisEquiv21 H g i j z
  have len : b < w.val.length := hn
  have pl : w.val.take b ≠ [] := by
    intro h; have e := congrArg List.length h
    rw [List.length_take_of_le (Nat.le_of_lt len),List.length_nil] at e
    omega
  have pr : w.val.drop b ≠ [] := by
    intro h; have e := congrArg List.length h
    rw [List.length_drop,List.length_nil] at e
    omega
  obtain ⟨t,L,R⟩ := cut (show H.Path i j (w.val.take b ++ w.val.drop b) by
    rw [List.take_append_drop]; exact w.property.1)
  let l₀ : OriginalPositivePath21 H i t := ⟨w.val.take b,L,pl⟩
  let r₀ : OriginalPositivePath21 H t j := ⟨w.val.drop b,R,pr⟩
  let l := (actualCOSIndexedTensorBasisEquiv21 H g i t).symm l₀
  let r := (actualCOSIndexedTensorBasisEquiv21 H g t j).symm r₀
  have hl : actualCOSShapeWord21 H g l = (actualCOSShapeWord21 H g z).take b :=
    congrArg Subtype.val ((actualCOSIndexedTensorBasisEquiv21 H g i t).apply_symm_apply l₀)
  have hr : actualCOSShapeWord21 H g r = (actualCOSShapeWord21 H g z).drop b :=
    congrArg Subtype.val ((actualCOSIndexedTensorBasisEquiv21 H g t j).apply_symm_apply r₀)
  refine ⟨t,l,r,hl,hr,?_,?_,?_⟩
  · rw [←eachShapeMark21 H g l,hl,List.map_take,eachShapeMark21 H g z]
  · rw [←eachShapeMark21 H g r,hr,List.map_drop,eachShapeMark21 H g z]
  · have hs : (actualCOSShapeWord21 H g l,actualCOSShapeWord21 H g r) ∈ splits (actualCOSShapeWord21 H g z) :=
      mem_splits.mpr (by rw [hl,hr,List.take_append_drop])
    rw [actualCOSPhysicalDeconcat_coefficient21]
    have hc : (splits (actualCOSShapeWord21 H g z)).count
        (actualCOSShapeWord21 H g l,actualCOSShapeWord21 H g r) = 1 :=
      countOnceLawful21 (splits_nodup _) hs
    simpa only [Nat.cast_one] using congrArg (fun n : ℕ => (n:k)) hc

#print axioms actualCOSPhysicalDeconcat_coefficient21
#print axioms actualCOSPhysicalDeconcat_eachGap21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end