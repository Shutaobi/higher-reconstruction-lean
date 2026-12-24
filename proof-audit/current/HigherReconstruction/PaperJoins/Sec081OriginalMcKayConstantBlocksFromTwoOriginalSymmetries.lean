import HigherReconstruction.PaperJoins.Sec081D5CovariantZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Direct Schur calculation on the eight ORIGINAL D5 covariant slots:
at the binary origin every matrix commuting with the displayed rotation and
reflection has one scalar on each of the six labelled summands. In particular
the two two-dimensional representations contribute one character each, not
four unrelated diagonal entries. No representation classification is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
universe u
variable {K : Type u} [Field K] [CharZero K]
set_option autoImplicit false
set_option maxHeartbeats 1000000

def originalRotationPair81 : Slot → ℤ × ℤ
 | .free | .long => (0,1)
 | .n => (1,0) | .nh => (-1,1)
 | .s => (1,-1) | .sh => (-1,0)
 | .pos | .neg => (0,-1)

omit [CharZero K] in
private theorem originalRotationScalarAtSlot81 (a : K) (slot0 : Slot) :
    weight a slot0 = ((originalRotationPair81 slot0).1 : K) * a + ((originalRotationPair81 slot0).2 : K) := by
  cases slot0 <;> simp [weight, originalRotationPair81] <;> ring

-- The six distinct linear polynomials in a stay distinct over EVERY
-- characteristic-zero field carrying this primitive sixth root.
private theorem originalSeparatedRotationSignatures81 {a : K} (ha : a^2-a+1=0)
    {slot0 t : Slot} (h : weight a slot0 = weight a t) : originalRotationPair81 slot0 = originalRotationPair81 t := by
  let m := (originalRotationPair81 slot0).1 - (originalRotationPair81 t).1
  let n := (originalRotationPair81 slot0).2 - (originalRotationPair81 t).2
  have hl : (m : K)*a + (n : K) = 0 := by
    rw [originalRotationScalarAtSlot81, originalRotationScalarAtSlot81] at h
    dsimp only [m,n]
    push_cast
    linear_combination h
  have hn : (m:K)^2 + (m:K)*(n:K) + (n:K)^2 = 0 := by
    linear_combination (m:K)^2 * ha - ((m:K)*a - (m:K) - (n:K))*hl
  have hnZ : m^2 + m*n + n^2 = (0:ℤ) := by exact_mod_cast hn
  by_contra hnEq
  have cert (j k : Slot) (hne : originalRotationPair81 j ≠ originalRotationPair81 k) :
      let u := (originalRotationPair81 j).1-(originalRotationPair81 k).1
      let v := (originalRotationPair81 j).2-(originalRotationPair81 k).2
      u^2+u*v+v^2 ≠ 0 := by
    cases j <;> cases k <;> (first | exact (hne rfl).elim | decide)
  exact cert slot0 t hnEq hnZ

private theorem originalTwinCollisionPairs81 (j l : Slot) (h : originalRotationPair81 j = originalRotationPair81 l)
    (hne : j ≠ l) : (j=.free ∧ l=.long) ∨ (j=.long ∧ l=.free) ∨
                     (j=.pos ∧ l=.neg) ∨ (j=.neg ∧ l=.pos) := by
  cases j <;> cases l <;> simp_all [originalRotationPair81]

def originalClosedSlotRepresentative81 : Option Moment.V → Slot
  | none => .free
  | some j => ![Slot.long,.n,.s,.pos,.neg] j

theorem originalAllSixConstantMcKayScalarsAtBinaryOrigin81
    (a i : K) (ha : a^2-a+1=0) (hi : i^2 = -1) (M : Slot → Slot → K)
    (rotation : ∀ j l, weight a j * M j l = M j l * weight a l)
    (reflection : ∀ j l, refWeight i j * M (twin j) (twin l) = M j l * refWeight i l) :
    (∀ j l, j ≠ l → M j l = 0) ∧
    ∀ j, M j j = M (originalClosedSlotRepresentative81 (colour j))
                     (originalClosedSlotRepresentative81 (colour j)) := by
  have i0 : i ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  have inet : i ≠ -i := by
    intro h
    have e : (2:K)*i = 0 := by linear_combination h
    exact (mul_ne_zero (by norm_num) i0) e
  have rf (slot0 : Slot) : refWeight i slot0 ≠ 0 := by cases slot0 <;> simp [refWeight, i0]
  have tw (slot0 : Slot) : M (twin slot0) (twin slot0) = M slot0 slot0 := by
    refine mul_left_cancel₀ (rf slot0) ?_
    exact (reflection slot0 slot0).trans (mul_comm _ _)
  constructor
  · intro j l jne
    by_contra nz
    have we : weight a j = weight a l := by
      apply mul_right_cancel₀ nz
      exact (rotation j l).trans (mul_comm _ _)
    have diff (hj : twin j = j) (hl : twin l = l) : refWeight i j = refWeight i l := by
      apply mul_right_cancel₀ nz
      simpa only [hj, hl] using (reflection j l).trans (mul_comm _ _)
    rcases originalTwinCollisionPairs81 j l (originalSeparatedRotationSignatures81 ha we) jne with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h := diff rfl rfl
      norm_num [refWeight] at h
    · have h := diff rfl rfl
      norm_num [refWeight] at h
    · exact inet (diff rfl rfl)
    · exact inet (diff rfl rfl).symm
  · intro j
    cases j
    case nh => exact tw .n
    case sh => exact tw .s
    all_goals rfl

#print axioms originalAllSixConstantMcKayScalarsAtBinaryOrigin81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
