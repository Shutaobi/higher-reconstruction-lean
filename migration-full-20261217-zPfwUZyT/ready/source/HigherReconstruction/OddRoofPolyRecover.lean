import HigherReconstruction.OddRoofPolyRows
/-! Joint degree and exterior change identify exactly one cell
coefficient for each graded polyvector coefficient. Arbitrary products
over arity and shift are allowed; no finite Laurent support across
different cells is imposed. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.Series (Poly)
variable [Fintype I] [DecidableEq I] {n : ℕ}


variable [CharZero k] (z : Labels I)
  {W : ℕ} {d r : ℤ} {y : ℤ → Rows k I d}

structure Aligned (W : ℕ) (r : ℤ) (y : ℤ → Rows k I d) : Prop where
  width : ∀ a n (m : Cell I n), (y a n).val m ∈ exteriorPart k I (a+n-(m.count none:ℤ))
  mask : ∀ a (n : ℕ), ¬r ≤ -(W:ℤ) * (d-(n:ℤ)) + a → y a n = 0

theorem aligned (x : space k I W (d-1) r) : Aligned W r (rows z x) :=
  ⟨fun a _ m => rows_width z x a m,fun a _ => rows_mask z x a⟩

theorem support_width {a : ℤ} {x : Exterior k I} {b : ℤ × Finset I}
    (h : x ∈ exteriorPart k I a) (e : (joint z k).repr x b ≠ 0) : (b.2.card:ℤ)=a := by
  rw [exteriorPart] at h
  split at h
  · rename_i ha
    exact (congrArg Nat.cast (joint_width_support z h e)).trans (Int.toNat_of_nonneg ha)
  rw [Submodule.mem_bot] at h
  exact (e (by rw [h,map_zero,Finsupp.zero_apply])).elim

theorem support_row (hy : Aligned W r y) (a : ℤ) (m : Cell I n) (b : ℤ × Finset I)
    (e : (joint z k).repr ((y a n).val m) b ≠ 0) :
    α m b=a ∧ Fits (d-1) (fun j => r ≤ wt W j) (key m b) := by
  have eg := joint_total_support z (show (y a n).val m ∈ piece k I (d+(m.count none:ℤ))
    from (y a n).property m) e
  have ew := support_width z (hy.width a n m) e
  have he : α m b = a := by unfold α; omega
  have hd : deg (key m b).s (key m b).r = d-1 := by rw [key_deg];omega
  refine ⟨he,hd,?_⟩
  dsimp only
  rw [key_weight W m b hd,he]
  by_contra bad
  apply e
  rw [hy.mask a n bad]
  change (joint z k).repr 0 b = _
  rw [map_zero,Finsupp.zero_apply]

def readSlot (y : ℤ → Rows k I d) (u : Slot I) : k :=
  χ k (orient z d (decode u)) *
    (joint z k).repr ((y (α u.1.2 u.2) u.1.1).val u.1.2) u.2

def readKey (y : ℤ → Rows k I d) (j : Key I) : k :=
  readSlot z y ((decodeEquiv I).symm j)

theorem readKey_at (y : ℤ → Rows k I d) (m : Cell I n) (b : ℤ × Finset I) :
    readKey z y (key m b) = χ k (orient z d (key m b)) *
      (joint z k).repr ((y (α m b) n).val m) b := by
  rw [readKey,show key m b = (decodeEquiv I) (⟨_,m⟩,b) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem readKey_fit (hy : Aligned W r y) (j : Key I) (h : readKey z y j ≠ 0) :
    Fits (d-1) (fun i => r ≤ wt W i) j := by
  obtain ⟨⟨⟨m,v⟩,b⟩,rfl⟩ := decode_surjective j
  change readKey z y (key v b) ≠ 0 at h
  rw [readKey_at] at h
  exact (support_row z hy _ v b (right_ne_zero_of_mul h)).2

theorem readKey_left (x : space k I W (d-1) r) (j : Key I) :
    readKey z (rows z x) j = entry j x.val := by
  obtain ⟨⟨⟨n,m⟩,b⟩,rfl⟩ := decode_surjective j
  change readKey z (rows z x) (key m b) = entry (key m b) x.val
  rw [readKey_at,rows_component,component,if_pos rfl,← mul_assoc,sign_square,one_mul]

theorem inject_rows : Function.Injective (rows (W:=W) (d:=d) (r:=r) (k:=k) z) := by
  intro x t e
  apply Subtype.ext
  apply HigherReconstruction.OddRoof.DiscChart.Weight.ext
  intro j
  rw [← readKey_left z x,← readKey_left z t,e]

theorem restore (hy : Aligned W r y) :
    ∃ x : space k I W (d-1) r, rows z x = y := by
  obtain ⟨x,hx⟩ := realize (S:=fun i : Key I => r ≤ wt W i) (d:=d-1) (readKey z y)
  have v (j : Key I) : entry j x.val = readKey z y j := by
    by_cases g : Fits (d-1) (fun i => r ≤ wt W i) j
    · exact hx j g
    rw [x.property _ g]
    exact (Classical.byContradiction fun h : readKey z y j ≠ 0 => g (readKey_fit z hy j h)).symm
  refine ⟨x,funext fun a => rows_ext z ?_⟩
  intro n m b
  rw [rows_component,component]
  split
  · rename_i e
    rw [v,readKey_at,e,← mul_assoc,sign_square,one_mul]
  rename_i bad
  exact (Classical.byContradiction fun h : (joint z k).repr ((y a n).val m) b ≠ 0 =>
    bad (support_row z hy a m b h).1).symm

#print axioms aligned
#print axioms support_width
#print axioms support_row
#print axioms readKey_at
#print axioms readKey_fit
#print axioms readKey_left
#print axioms inject_rows
#print axioms restore
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
