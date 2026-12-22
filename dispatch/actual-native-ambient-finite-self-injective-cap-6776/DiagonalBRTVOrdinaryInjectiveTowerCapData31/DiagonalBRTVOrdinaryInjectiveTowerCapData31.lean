import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTower31

/-! A finite cap of the same ordinary injective tower: before the top
one keeps the original coinduced objects; at the top one uses its own
cosyzygy. Length zero is the identity augmentation of the source. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExtTest
universe u

def actualInjectiveTowerZeroObject31 (A : Type u) [CommRing A] : Object A :=
  { V := ↥(⊥ : Submodule A A) }

theorem actualInjectiveTowerZeroObject_subsingleton31 (A : Type u) [CommRing A] :
    Subsingleton (actualInjectiveTowerZeroObject31 A).V := by
  change Subsingleton (↥(⊥ : Submodule A A))
  constructor
  intro x y
  exact Subtype.ext (((Submodule.mem_bot A).mp x.property).trans
    ((Submodule.mem_bot A).mp y.property).symm)

theorem actualInjectiveTowerZeroObject_injective31 (A : Type u) [CommRing A] :
    Module.Injective A (actualInjectiveTowerZeroObject31 A).V := by
  letI := actualInjectiveTowerZeroObject_subsingleton31 A
  constructor
  intro X Y _ _ _ _ f hf g
  exact ⟨0, fun _ => Subsingleton.elim _ _⟩

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]

def actualInjectiveTowerTargetObject31 (Q : Object A) (j : ℕ) : Object A :=
  { V := (actualInjectiveTowerEmbedding31 k Q j).J }

theorem actualInjectiveTowerObject_afterShift31 (Q : Object A) (j : ℕ) :
    actualInjectiveTowerObject31 k (shiftObj k Q) j = actualInjectiveTowerObject31 k Q (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (shiftObj k) ih

theorem actualInjectiveTowerTargetObject_afterShift31 (Q : Object A) (j : ℕ) :
    actualInjectiveTowerTargetObject31 k (shiftObj k Q) j =
      actualInjectiveTowerTargetObject31 k Q (j+1) :=
  congrArg (fun T : Object A => ({ V := (inc k T).J } : Object A))
    (actualInjectiveTowerObject_afterShift31 k Q j)

structure ActualInjectiveTowerCap31 (Q : Object A) (n : ℕ) where
  term : ℕ → Object A
  d : ∀ j, (term j).V →ₗ[A] (term (j+1)).V
  aug : Q.V →ₗ[A] (term 0).V
  aug_mono : Function.Injective aug
  aug_exact : Function.Exact aug (d 0)
  step_exact : ∀ j, Function.Exact (d j) (d (j+1))
  inj : ∀ j, Module.Injective A (term j).V
  zero_above : ∀ j, n < j → Subsingleton (term j).V
  top : term n = actualInjectiveTowerObject31 k Q n
  before_top : ∀ j, j < n → term j = actualInjectiveTowerTargetObject31 k Q j

def actualInjectiveTowerZeroCapTerm31 (Q : Object A) : ℕ → Object A
  | 0 => Q
  | .succ _ => actualInjectiveTowerZeroObject31 A

def actualInjectiveTowerCapZero31 (Q : Object A) (h : Module.Injective A Q.V) :
    ActualInjectiveTowerCap31 k Q 0 where
  term := actualInjectiveTowerZeroCapTerm31 Q
  d _ := 0
  aug := LinearMap.id
  aug_mono := fun _ _ e => e
  aug_exact := by
    apply LinearMap.exact_iff.mpr
    ext x
    change (0 : Q.V →ₗ[A] (actualInjectiveTowerZeroObject31 A).V) x = 0 ↔ ∃ y : Q.V, y = x
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  step_exact j := by
    apply LinearMap.exact_iff.mpr
    ext x
    change (0 : (actualInjectiveTowerZeroObject31 A).V →ₗ[A]
        (actualInjectiveTowerZeroObject31 A).V) x = 0 ↔
      ∃ y : (actualInjectiveTowerZeroCapTerm31 Q j).V,
        (0 : (actualInjectiveTowerZeroCapTerm31 Q j).V →ₗ[A]
          (actualInjectiveTowerZeroObject31 A).V) y = x
    letI := actualInjectiveTowerZeroObject_subsingleton31 A
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  inj j := by
    cases j with
    | zero => exact h
    | succ _ => exact actualInjectiveTowerZeroObject_injective31 A
  zero_above j hj := by
    cases j with
    | zero => exact (Nat.not_lt_zero 0 hj).elim
    | succ _ => exact actualInjectiveTowerZeroObject_subsingleton31 A
  top := rfl
  before_top j hj := (Nat.not_lt_zero j hj).elim

theorem actualInjectiveTowerCapZero_aug31 (Q : Object A) (h : Module.Injective A Q.V) (x : Q.V) :
    (actualInjectiveTowerCapZero31 k Q h).aug x = x := rfl

#print axioms actualInjectiveTowerCapZero_aug31
#print axioms actualInjectiveTowerZeroObject_injective31
#print axioms actualInjectiveTowerObject_afterShift31
#print axioms actualInjectiveTowerCapZero31
end HigherReconstruction.FiniteQuotient.ExtTest
