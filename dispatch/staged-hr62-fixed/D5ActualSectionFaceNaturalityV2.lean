import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! A commuting square of the given section restrictions forces the
endomorphism face square. One checks on the original sections and clears
the two denominators, rather than assuming a new compatible End square.
The two monoids may be different: the chart intersection and the base
principal open use their own actual denominators. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {R A B C D : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- The image of the original chart sections detects morphisms after
the two actual restrictions. The first denominator is still a unit
on the final target, as it is on the actual overlap base change. -/
theorem end_eq_on_twoSectionRestrictions
    (P S : Submonoid R) (j : A →ₗ[R] B) (t : B →ₗ[R] D)
    [IsLocalizedModule P j] [IsLocalizedModule S t]
    (survives : ∀ p : P, Function.Injective (fun z : D => (p:R) • z))
    (f g : Module.End R D) (readback : ∀ x, f (t (j x)) = g (t (j x))) :
    f = g := by
  have middle (y : B) : f (t y) = g (t y) := by
    obtain ⟨⟨x,p⟩,hp⟩ := IsLocalizedModule.surj P j y
    change (p:R) • y = j x at hp
    apply survives p
    calc
      (p:R) • f (t y) = f (t ((p:R) • y)) := by rw [map_smul,map_smul]
      _ = g (t ((p:R) • y)) := by rw [hp]; exact readback x
      _ = (p:R) • g (t y) := by rw [map_smul,map_smul]
  apply LinearMap.ext
  intro z
  obtain ⟨⟨y,s⟩,hs⟩ := IsLocalizedModule.surj S t z
  change (s:R) • z = t y at hs
  have injectiveDenom : Function.Injective (fun z : D => (s:R) • z) :=
    ((Module.End.isUnit_iff (algebraMap R (Module.End R D) (s:R))).mp
      (IsLocalizedModule.map_units (S:=S) t s)).1
  apply injectiveDenom
  calc
    (s:R) • f z = f (t y) := by rw [← map_smul,hs]
    _ = g (t y) := middle y
    _ = (s:R) • g z := by rw [← map_smul,hs]

/-- For any original chart endomorphism, the two actual four-edge
readbacks of its local restrictions agree on the final overlap. -/
theorem sameFixtureEnd_face_of_sectionSquare
    (P S : Submonoid R) (j : A →ₗ[R] B) (t : B →ₗ[R] D)
    [IsLocalizedModule P j] [IsLocalizedModule S t]
    (survives : ∀ p : P, Function.Injective (fun z : D => (p:R) • z))
    (u : A →ₗ[R] C) (j' : C →ₗ[R] D) (sections : ∀ x, j' (u x) = t (j x))
    (a : Module.End R A) (b : Module.End R B) (c : Module.End R C)
    (left right : Module.End R D)
    (onB : ∀ x, b (j x) = j (a x))
    (onC : ∀ x, c (u x) = u (a x))
    (onLeft : ∀ x, left (j' x) = j' (c x))
    (onRight : ∀ y, right (t y) = t (b y)) :
    left = right := by
  apply end_eq_on_twoSectionRestrictions P S j t survives
  intro x
  calc
    left (t (j x)) = left (j' (u x)) := congrArg left (sections x).symm
    _ = j' (c (u x)) := onLeft (u x)
    _ = j' (u (a x)) := congrArg j' (onC x)
    _ = t (j (a x)) := sections (a x)
    _ = t (b (j x)) := congrArg t (onB x).symm
    _ = right (t (j x)) := (onRight (j x)).symm

#print axioms end_eq_on_twoSectionRestrictions
#print axioms sameFixtureEnd_face_of_sectionSquare
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
