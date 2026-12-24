import HigherReconstruction.PaperJoins.Sec033ActualEvenRelativeProjectionOnAllFilteredTails
import HigherReconstruction.PaperJoins.Sec033ActualHKRAverageEulerGroundAndRelativePeriod
import HigherReconstruction.DiagonalNormalSingleton

/-! Remark3.3 the literal checked HKR singleton projection: the eta-free
source key gives the SAME original cochain; eta-containing gives zero
after the actual even relative projection. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (key tag decode_surjective)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
open Finset
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I) (z : Weight.Labels I)
set_option maxHeartbeats 1000000

private theorem singleton_cell_no_eta33 {n : ℕ} (m : Cell I n) (b : ℤ × Finset I)
    (h : none ∉ (key m b).s) : ∀ i, m.word i ≠ none := by
  have e : m.count none=0 := by
    by_contra hn
    exact h (by simp [key,tag,hn])
  intro i hi
  have hpos : 0 < countColor m.word none := by
    rw [countColor]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [m.card,e] at hpos
  omega

omit [DecidableEq I] in
private theorem singleton_cell_has_eta33 {n : ℕ} (m : Cell I n) (b : ℤ × Finset I)
    (h : none ∈ (key m b).s) : ∃ i, m.word i = none := by
  apply m.exists_at none
  by_contra! hn
  have e : m.count none=0 := by omega
  simp [key,tag,e] at h

omit [CharZero k] in
private theorem ground_ofFn33 {n : ℕ} (w : Fin n → B.S × ℤ) :
    periodGround33 (List.ofFn w) = List.ofFn (fun i => ((w i).1,0)) := by
  rw [periodGround33,plain,List.map_ofFn,List.map_ofFn]
  rfl

omit [CharZero k] in
private theorem power_ofFn33 {n : ℕ} (w : Fin n → B.S × ℤ) :
    periodPower33 (List.ofFn w) = ∑ i,(w i).2 := by
  simp [periodPower33,List.map_ofFn,List.sum_ofFn]

theorem singleton_projection_no_eta33 (j : Weight.Key I) (hj : none ∉ j.s) :
    evenRelativeProjection33 (singleton B z j) = singleton B z j := by
  obtain ⟨⟨⟨N,m⟩,b⟩,hkey⟩ := decode_surjective j
  change key m b = j at hkey
  subst j
  have hc := singleton_cell_no_eta33 m b hj
  funext v
  induction v using List.ofFnRec with
  | h n w =>
    rw [evenRelativeProjection_eval33,ground_ofFn33 B,power_ofFn33 B]
    by_cases e : n=N
    · subst n
      rw [singleton_read,singleton_read,map_smul,eulerTerm,eulerTerm,B.shift_basic]
      have hw : B.basic ∘ w =
          (fun i => period k (w i).2 • B.basic ((w i).1,0)) := by
        funext i
        change B.basic (w i) = period k (w i).2 • B.basic ((w i).1,0)
        rw [B.basic_eq (w i),B.basic_eq ((w i).1,0)]
        change period k (w i).2 • (w i).1.val =
          period k (w i).2 • (period k 0 • (w i).1.val)
        rw [show period k 0=1 from rfl,one_smul]
      rw [hw,CF.actual_average_without_euler_period33 B m.word hc,mul_smul_comm]
      rfl
    · rw [singleton_other B z m b e,singleton_other B z m b e,map_zero]

theorem singleton_projection_eta33 (j : Weight.Key I) (hj : none ∈ j.s) :
    evenRelativeProjection33 (singleton B z j) = 0 := by
  obtain ⟨⟨⟨N,m⟩,b⟩,hkey⟩ := decode_surjective j
  change key m b = j at hkey
  subst j
  have hc := singleton_cell_has_eta33 m b hj
  funext v
  induction v using List.ofFnRec with
  | h n w =>
    rw [evenRelativeProjection_eval33,ground_ofFn33 B,power_ofFn33 B]
    by_cases e : n=N
    · subst n
      rw [singleton_read,eulerTerm]
      have hw : B.basic ∘ (fun i : Fin N => ((w i).1,0)) =
          (fun i => B.basic ((w i).1,0)) := rfl
      rw [hw,CF.actual_average_with_euler_ground33 B m.word hc,mul_zero,map_zero,smul_zero,map_zero]
      rfl
    · rw [singleton_other B z m b e,map_zero]
      rfl

theorem singleton_projection_eta_split33 (j : Weight.Key I) :
    evenRelativeProjection33 (singleton B z j) =
      if none ∈ j.s then 0 else singleton B z j := by
  by_cases h : none ∈ j.s
  · rw [if_pos h,singleton_projection_eta33 B z j h]
  · rw [if_neg h,singleton_projection_no_eta33 B z j h]

#print axioms singleton_projection_no_eta33
#print axioms singleton_projection_eta33
#print axioms singleton_projection_eta_split33
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
