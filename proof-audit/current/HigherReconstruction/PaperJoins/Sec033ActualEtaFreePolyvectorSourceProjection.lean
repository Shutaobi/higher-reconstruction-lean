import HigherReconstruction.DiagonalNormalSingleton
import HigherReconstruction.DiagonalNormalKeyAtom

/-! Remark3.3 relative source: the actual full polyvector coordinate
product splits by presence of the period direction η (none). This is
the literal coefficient projection, preserving the exact existing weights. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open HigherReconstruction.ContactFormal.Series
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical
variable {k I : Type} [Field k] [DecidableEq I]
set_option maxHeartbeats 750000

def EtaFree33 (x : Poly k I) : Prop := ∀ s : Finset (Option I), none ∈ s → x s = 0

def etaFreeProjection33 : Module.End k (Poly k I) where
  toFun x s := if none ∈ s then 0 else x s
  map_add' x y := by
    funext s
    by_cases h : none ∈ s <;> simp [h]
  map_smul' c x := by
    funext s
    by_cases h : none ∈ s <;> simp [h]

@[simp] theorem etaFreeProjection_apply33 (x : Poly k I) (s : Finset (Option I)) :
    etaFreeProjection33 x s = if none ∈ s then 0 else x s := rfl

theorem etaFreeProjection_entry33 (x : Poly k I) (j : Key I) :
    entry j (etaFreeProjection33 x) = if none ∈ j.s then 0 else entry j x := by
  rw [entry_apply,etaFreeProjection_apply33]
  split <;> simp [entry_apply]

theorem etaFreeProjection_etaFree33 (x : Poly k I) : EtaFree33 (etaFreeProjection33 x) := by
  intro s hs
  rw [etaFreeProjection_apply33,if_pos hs]

theorem etaFreeProjection_id33 {x : Poly k I} (hx : EtaFree33 x) : etaFreeProjection33 x = x := by
  funext s
  rw [etaFreeProjection_apply33]
  split
  · exact (hx _ ‹none ∈ s›).symm
  · rfl

theorem etaFreeProjection_space33 {W : ℕ} {p r : ℤ} {x : Poly k I}
    (hx : x ∈ space k I W p r) : etaFreeProjection33 x ∈ space k I W p r := by
  intro j hj
  rw [etaFreeProjection_entry33]
  split
  · rfl
  · exact hx j hj

theorem etaFreeProjection_keyAtom33 (j : Key I) (c : k) :
    etaFreeProjection33 (Cut.keyAtom j c) =
      if none ∈ j.s then 0 else Cut.keyAtom j c := by
  apply ext
  intro i
  rw [etaFreeProjection_entry33]
  by_cases hn : none ∈ j.s
  · rw [if_pos hn,Cut.entry_keyAtom]
    by_cases hi : i=j
    · subst i
      rw [if_pos hn,map_zero]
    · rw [if_neg hi]
      split <;> rfl
  · rw [if_neg hn,Cut.entry_keyAtom]
    by_cases hi : i=j
    · subst i
      rw [if_neg hn]
    · rw [if_neg hi]
      split <;> rfl

#print axioms etaFreeProjection_entry33
#print axioms etaFreeProjection_space33
#print axioms etaFreeProjection_keyAtom33
end HigherReconstruction.OddRoof.DiscChart.Weight
