import HigherReconstruction.PaperJoins.Sec081OriginalMcKayConstantBlocksFromTwoOriginalSymmetries
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

/-! Criterion supplying the complete old fibre character input from one faithful,
labelled eight-slot McKay realization. The conormal nilpotence is only on the
commutative binary cover (already known from the three original D5 coordinates).
Neither characters nor a radical claim on the original noncommutative ring is
assumed. -/
set_option maxRecDepth 9000
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
universe u
variable {K B D : Type u} [Field K] [CharZero K] [CommRing B] [Algebra K B] [Ring D] [Algebra K D]
set_option autoImplicit false
set_option maxHeartbeats 1600000

local instance actualEightSlotsFinite81 : Fintype Slot where
  elems := {.free,.long,.n,.nh,.s,.sh,.pos,.neg}
  complete := by intro j; cases j <;> decide

private theorem colour_rep81 (v : Option Moment.V) : colour (originalClosedSlotRepresentative81 v) = v := by
  rcases v with _ | v
  · rfl
  · fin_cases v <;> rfl

private theorem originalMatrixPowAtScalarOrigin81 (I : Ideal B) (M : Matrix Slot Slot B)
    (h : ∀ j l, M j l ∈ I) (k : ℕ) :
    ∀ j l, (M^k) j l ∈ I^k := by
  induction k with
  | zero => intro j l; simp
  | succ n ih =>
    intro j l
    rw [pow_succ M n, Matrix.mul_apply, pow_succ I n]
    exact (I^n * I).sum_mem (fun b _ => Ideal.mul_mem_mul (ih j b) (h b l))

theorem originalOldFibreSixCharactersAndRadicalFromEightActualBinarySlots81
    (a i : K) (ha : a^2-a+1=0) (hi : i^2 = -1)
    (ε : B →ₐ[K] K) (upperNil : (RingHom.ker ε.toRingHom)^24 = ⊥)
    (ρ : D →ₐ[K] Matrix Slot Slot B) (faith : Function.Injective ρ)
    (E : Option Moment.V → D)
    (mark : ∀ v j, ε (ρ (E v) j j) = if colour j = v then 1 else 0)
    (rotation : ∀ x j l, weight a j * ε (ρ x j l) = ε (ρ x j l) * weight a l)
    (reflection : ∀ x j l, refWeight i j * ε (ρ x (twin j) (twin l)) = ε (ρ x j l) * refWeight i l) :
    ∃ χ : Option Moment.V → D →ₐ[K] K,
      (∀ v x, χ v x = ε (ρ x (originalClosedSlotRepresentative81 v) (originalClosedSlotRepresentative81 v))) ∧
      (∀ v w, χ v (E w) = if w=v then 1 else 0) ∧
      (∀ x, (∀ v, χ v x=0) → x^24=0) := by
  classical
  let C (x : D) (j l : Slot) := ε (ρ x j l)
  have o (x : D) := originalAllSixConstantMcKayScalarsAtBinaryOrigin81 a i ha hi (C x) (rotation x) (reflection x)
  let χ (v : Option Moment.V) : D →ₐ[K] K := {
    toFun := fun x => C x (originalClosedSlotRepresentative81 v) (originalClosedSlotRepresentative81 v)
    map_zero' := by simp [C]
    map_one' := by simp [C]
    map_add' := by intro x y; simp [C]
    map_mul' := by
      intro x y
      let j := originalClosedSlotRepresentative81 v
      change ε (ρ (x*y) j j) = C x j j * C y j j
      rw [map_mul,Matrix.mul_apply,map_sum]
      rw [Finset.sum_eq_single j]
      · exact map_mul ε _ _
      · intro k _ kj
        rw [map_mul]
        exact mul_eq_zero_of_left ((o x).1 j k (Ne.symm kj)) _
      · intro hn
        exact (hn (Finset.mem_univ j)).elim
    commutes' := by
      intro k
      simp [C, Algebra.algebraMap_eq_smul_one] }
  refine ⟨χ, fun _ _ => rfl, ?_, ?_⟩
  · intro v w
    change ε (ρ (E w) (originalClosedSlotRepresentative81 v) (originalClosedSlotRepresentative81 v)) = _
    rw [mark,colour_rep81]
    by_cases h : v=w <;> simp [h, Ne.symm]
  · intro x hx
    let I := RingHom.ker ε.toRingHom
    have rad (j l : Slot) : ρ x j l ∈ I := by
      change C x j l = 0
      by_cases e : j=l
      · subst l
        exact ((o x).2 j).trans (hx (colour j))
      · exact (o x).1 j l e
    apply faith
    rw [map_pow,map_zero]
    ext j l
    have h := originalMatrixPowAtScalarOrigin81 I (ρ x) rad 24 j l
    rw [show I^24 = ⊥ from upperNil] at h
    exact h

#print axioms originalOldFibreSixCharactersAndRadicalFromEightActualBinarySlots81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
