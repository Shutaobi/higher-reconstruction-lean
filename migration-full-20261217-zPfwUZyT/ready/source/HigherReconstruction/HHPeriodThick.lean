import HigherReconstruction.HHPeriodFunctor

/-!
# §4.1: the two thick-closure arguments

All five vertical maps are induced by the very same functor. In the
eventual case each cone or shifted summand may lower the cutoff.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

theorem post_split {s : ℤ} {a : C.Hom X Y} {b : C.Hom Y X}
    (ha : a ∈ C.W X Y s) (hb : b ∈ C.W Y X (-s)) (e : C.mul a b = C.one X)
    (Z : O) (i : ℤ) (x : C.W Z X i) :
    C.post hb Z (i+s) i (by omega) (C.post ha Z i (i+s) rfl x) = x := by
  apply Subtype.ext
  change C.mul (C.mul x.val a) b = x.val
  rw [C.assoc,e,C.mul_one]

theorem pre_split {s : ℤ} {a : C.Hom X Y} {b : C.Hom Y X}
    (ha : a ∈ C.W X Y s) (hb : b ∈ C.W Y X (-s)) (e : C.mul a b = C.one X)
    (Z : O) (i : ℤ) (x : C.W X Z i) :
    C.pre ha Z (i + -s) i (by omega) (C.pre hb Z i (i + -s) (by omega) x) = x := by
  apply Subtype.ext
  change C.mul a (C.mul b x.val) = x.val
  rw [← C.assoc,e,C.one_mul]

end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

theorem target_thick (all : Bool) (T : O) : C.Thick (F.Comparison all T) := by
  constructor
  · intro A B s a b ha hb e hB
    refine Range.translate hB s (fun i hi => ?_)
    exact retract (F.atDeg T A i) (F.atDeg T B (i+s))
      (C.post_split ha hb e T i)
      (D.post_split (F.grade ha) (F.grade hb) (by rw [← F.mul,e,F.one]) (f T) i)
      (F.post ha T i (i+s) rfl) (F.post hb T (i+s) i (by omega)) hi
  · intro A B J a b c tri hA hB
    have t := F.tri tri
    refine Range.consecutive hA hB 1 (fun i h₀ h₁ h₃ h₄ => ?_)
    exact five (F.atDeg T A i) (F.atDeg T B i) (F.atDeg T J i)
      (F.atDeg T A (i+1)) (F.atDeg T B (i+1))
      (tri.cov₁ T i) (tri.cov₂ T i) (tri.cov₃ T i)
      (t.cov₁ (f T) i) (t.cov₂ (f T) i) (t.cov₃ (f T) i)
      (F.post tri.ga T i i (by omega)) (F.post tri.gb T i i (by omega))
      (F.post tri.gc T i (i+1) rfl) (F.post tri.ga T (i+1) (i+1) (by omega))
      h₀.surjective h₁ h₃ h₄.injective

theorem source_thick (all : Bool) (T : O) : C.Thick (fun X => F.Comparison all X T) := by
  constructor
  · intro A B s a b ha hb e hB
    refine Range.translate hB (-s) (fun i hi => ?_)
    exact retract (F.atDeg A T i) (F.atDeg B T (i + -s))
      (C.pre_split ha hb e T i)
      (D.pre_split (F.grade ha) (F.grade hb) (by rw [← F.mul,e,F.one]) (f T) i)
      (F.pre hb T i (i + -s) (by omega)) (F.pre ha T (i + -s) i (by omega)) hi
  · intro A B J a b c tri hA hB
    have t := F.tri tri
    refine Range.consecutive hA hB (-1) (fun i h₄ h₃ h₁ h₀ => ?_)
    exact five (F.atDeg B T (i + -1)) (F.atDeg A T (i + -1)) (F.atDeg J T i)
      (F.atDeg B T i) (F.atDeg A T i)
      (tri.ctr₁ T i) (tri.ctr₂ T i) (tri.ctr₃ T i)
      (t.ctr₁ (f T) i) (t.ctr₂ (f T) i) (t.ctr₃ (f T) i)
      (F.pre tri.ga T (i + -1) (i + -1) (by omega)) (F.pre tri.gc T (i + -1) i (by omega))
      (F.pre tri.gb T i i (by omega)) (F.pre tri.ga T i i (by omega))
      h₀.surjective h₁ h₃ h₄.injective

theorem all_pairs {Q : O} {all : Bool} (gen : C.Generator Q) (h : F.Comparison all Q Q)
    (X Y : O) : F.Comparison all X Y :=
  gen _ (F.source_thick all Y) (gen _ (F.target_thick all Q) h Y) X

theorem eventual_pairs {Q : O} (gen : C.Generator Q)
    (h : ∃ N : ℤ, ∀ i ≤ N, Function.Bijective (F.atDeg Q Q i)) (X Y : O) :
    ∃ N : ℤ, ∀ i ≤ N, Function.Bijective (F.atDeg X Y i) :=
  Range.eventually.mp (F.all_pairs (all := false) gen (Range.eventually.mpr h) X Y)

end Cat.Functor

end HigherReconstruction.Periodic
