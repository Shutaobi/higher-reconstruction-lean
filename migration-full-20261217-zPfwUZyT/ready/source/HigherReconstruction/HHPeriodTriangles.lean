import HigherReconstruction.HHPeriodCategory

/-!
# §4.1: representable exact sequences and generation

A selected triangle is accompanied by the exact parts of its ordinary
representable long exact sequences. Completion, shifts and generation are
separate standard structural inputs. In particular neither zero-detection
nor a factorization through a given roof is assumed.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

structure Triangle (a : C.Hom X Y) (b : C.Hom Y Z) (c : C.Hom Z X) : Prop where
  dist : C.Dist a b c
  ga : a ∈ C.W X Y 0
  gb : b ∈ C.W Y Z 0
  gc : c ∈ C.W Z X 1
  cov₁ (T : O) (i : ℤ) : Exact (C.post ga T i i (by omega)) (C.post gb T i i (by omega))
  cov₂ (T : O) (i : ℤ) : Exact (C.post gb T i i (by omega)) (C.post gc T i (i+1) rfl)
  cov₃ (T : O) (i : ℤ) : Exact (C.post gc T i (i+1) rfl) (C.post ga T (i+1) (i+1) (by omega))
  ctr₁ (T : O) (i : ℤ) : Exact (C.pre ga T (i + -1) (i + -1) (by omega))
    (C.pre gc T (i + -1) i (by omega))
  ctr₂ (T : O) (i : ℤ) : Exact (C.pre gc T (i + -1) i (by omega)) (C.pre gb T i i (by omega))
  ctr₃ (T : O) (i : ℤ) : Exact (C.pre gb T i i (by omega)) (C.pre ga T i i (by omega))

def Cones : Prop := ∀ {X Y : O} (a : C.Hom X Y), a ∈ C.W X Y 0 →
  ∃ (Z : O) (b : C.Hom Y Z) (c : C.Hom Z X), C.Triangle a b c

def Shifts : Prop := ∀ (X : O) (s : ℤ), ∃ Y, Nonempty (C.Iso Y X s)

/-- An arbitrary retract of a shifted object, and the cone operation.
This inclusion in the closure properties of a thick subcategory suffices
for the elimination principle below. -/
structure Thick (P : O → Prop) : Prop where
  split {X Y : O} {s : ℤ} {i : C.Hom X Y} {p : C.Hom Y X} :
    i ∈ C.W X Y s → p ∈ C.W Y X (-s) → C.mul i p = C.one X → P Y → P X
  cone {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X} :
    C.Triangle a b c → P X → P Y → P Z

def Generator (Q : O) : Prop := ∀ P : O → Prop, C.Thick P → P Q → ∀ Y, P Y

variable {C} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}

theorem Triangle.factor (h : C.Triangle a b c) {i : ℤ} {f : C.Hom T Y}
    (hf : f ∈ C.W T Y i) (e : C.mul f b = 0) :
    ∃ g ∈ C.W T X i, C.mul g a = f := by
  obtain ⟨g,hg⟩ := (h.cov₁ T i ⟨f,hf⟩).mp (Subtype.ext e)
  exact ⟨g.val,g.property,congrArg Subtype.val hg⟩

theorem Triangle.cone_zero (h : C.Triangle a b c) (u : C.Iso X Y 0)
    (eq : u.hom = a) : C.IsZero Z := by
  subst a
  have ab : C.mul u.hom b = 0 := by
    have e := (h.cov₁ X 0).zero ⟨C.one X,C.one_mem X⟩
    have w := congrArg Subtype.val e
    change C.mul (C.mul (C.one X) u.hom) b = 0 at w
    simpa only [C.one_mul] using w
  have ca : C.mul c u.hom = 0 := by
    have e := (h.cov₃ Z 0).zero ⟨C.one Z,C.one_mem Z⟩
    have w := congrArg Subtype.val e
    change C.mul (C.mul (C.one Z) c) u.hom = 0 at w
    simpa only [C.one_mul] using w
  have cz : C.mul (C.one Z) c = 0 := by rw [C.one_mul]; exact u.post_zero ca
  obtain ⟨g,hg⟩ := (h.cov₂ Z 0 ⟨C.one Z,C.one_mem Z⟩).mp (Subtype.ext cz)
  have e := congrArg Subtype.val hg
  change C.mul g.val b = C.one Z at e
  exact e.symm.trans (by rw [u.cancel_zero ab,C.mul_zero])

theorem Generator.detects (h : C.Generator X)
    (p : ∀ i : ℤ, ∀ f ∈ C.W X Z i, f = 0) : C.IsZero Z := by
  let P (Y : O) := ∀ i : ℤ, ∀ f ∈ C.W Y Z i, f = 0
  have t : C.Thick P := by
    constructor
    · intro A B s j r _ gr e hB i f hf
      have z := hB _ _ (C.mul_mem gr hf)
      rw [← C.one_mul f,← e,C.assoc,z,C.mul_zero]
    · intro A B D a b c tri hA hB i f hf
      have z := hB _ _ (C.mul_mem tri.gb hf)
      obtain ⟨g,hg⟩ := (tri.ctr₂ Z i ⟨f,hf⟩).mp (Subtype.ext z)
      have e := congrArg Subtype.val hg
      change C.mul c g.val = f at e
      exact e.symm.trans (by rw [hA _ _ g.property,C.mul_zero])
  exact h P t p Z 0 (C.one Z) (C.one_mem Z)

end Cat

end HigherReconstruction.Periodic
