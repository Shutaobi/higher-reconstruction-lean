import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTowerCapData31

/-! Prepend the original coinduced embedding. The new first
differential is the tail augmentation after the very same quotient. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExtTest
universe u
variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
variable {n : ℕ} (Q : Object A) (T : ActualInjectiveTowerCap31 k (shiftObj k Q) n)

def actualInjectiveTowerCapPrependTerm31 : ℕ → Object A
  | 0 => actualInjectiveTowerTargetObject31 k Q 0
  | j+1 => T.term j

def actualInjectiveTowerCapPrependD31 :
    ∀ j, (actualInjectiveTowerCapPrependTerm31 k Q T j).V →ₗ[A]
      (actualInjectiveTowerCapPrependTerm31 k Q T (j+1)).V
  | 0 => T.aug.comp (inc k Q).π
  | j+1 => T.d j

theorem actualInjectiveTowerCapPrependD_zero31 :
    actualInjectiveTowerCapPrependD31 k Q T 0 = T.aug.comp (inc k Q).π := rfl

theorem actualInjectiveTowerCapPrependAug_exact31 :
    Function.Exact (inc k Q).ι (actualInjectiveTowerCapPrependD31 k Q T 0) := by
  apply LinearMap.exact_iff.mpr
  ext x
  change T.aug ((inc k Q).π x) = 0 ↔ ∃ y, (inc k Q).ι y = x
  have h : T.aug ((inc k Q).π x) = 0 ↔ (inc k Q).π x = 0 := by
    constructor
    · intro h
      exact T.aug_mono (h.trans (map_zero T.aug).symm)
    · intro h
      exact (congrArg T.aug h).trans (map_zero T.aug)
  exact h.trans ((inc k Q).exact x)

theorem actualInjectiveTowerCapPrependHead_exact31 :
    Function.Exact (actualInjectiveTowerCapPrependD31 k Q T 0)
      (actualInjectiveTowerCapPrependD31 k Q T 1) := by
  apply LinearMap.exact_iff.mpr
  have h : LinearMap.range (T.aug.comp (inc k Q).π) = LinearMap.range T.aug := by
    ext x
    change (∃ y, T.aug ((inc k Q).π y) = x) ↔ ∃ c, T.aug c = x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(inc k Q).π y, hy⟩
    · rintro ⟨c, hc⟩
      obtain ⟨y, hy⟩ := (LinearMap.range (inc k Q).ι).mkQ_surjective c
      exact ⟨y, (congrArg T.aug hy).trans hc⟩
  change LinearMap.ker (T.d 0) = LinearMap.range (T.aug.comp (inc k Q).π)
  exact (LinearMap.exact_iff.mp T.aug_exact).trans h.symm

def actualInjectiveTowerCapPrepend31 : ActualInjectiveTowerCap31 k Q (n+1) where
  term := actualInjectiveTowerCapPrependTerm31 k Q T
  d := actualInjectiveTowerCapPrependD31 k Q T
  aug := (inc k Q).ι
  aug_mono := (inc k Q).mono
  aug_exact := actualInjectiveTowerCapPrependAug_exact31 k Q T
  step_exact j := by
    cases j with
    | zero => exact actualInjectiveTowerCapPrependHead_exact31 k Q T
    | succ j => exact T.step_exact j
  inj j := by
    cases j with
    | zero => exact (inc k Q).inj
    | succ j => exact T.inj j
  zero_above j hj := by
    cases j with
    | zero => exact (Nat.not_lt_zero (n+1) hj).elim
    | succ j => exact T.zero_above j (Nat.lt_of_succ_lt_succ hj)
  top := T.top.trans (actualInjectiveTowerObject_afterShift31 k Q n)
  before_top j hj := by
    cases j with
    | zero => rfl
    | succ j =>
      exact (T.before_top j (Nat.lt_of_succ_lt_succ hj)).trans
        (actualInjectiveTowerTargetObject_afterShift31 k Q j)

def actualInjectiveTowerCapOfTop31 (length : ℕ) :
    ∀ U : Object A, Module.Injective A (actualInjectiveTowerObject31 k U length).V →
      ActualInjectiveTowerCap31 k U length := by
  induction length with
  | zero =>
    intro U hU
    exact actualInjectiveTowerCapZero31 k U hU
  | succ j ih =>
    intro U hU
    have htail : Module.Injective A (actualInjectiveTowerObject31 k (shiftObj k U) j).V :=
      (congrArg (fun V : Object A => Module.Injective A V.V)
        (actualInjectiveTowerObject_afterShift31 k U j)).mpr hU
    exact actualInjectiveTowerCapPrepend31 k U (ih (shiftObj k U) htail)

#print axioms actualInjectiveTowerCapPrependD_zero31
#print axioms actualInjectiveTowerCapPrependAug_exact31
#print axioms actualInjectiveTowerCapPrependHead_exact31
#print axioms actualInjectiveTowerCapOfTop31
end HigherReconstruction.FiniteQuotient.ExtTest
