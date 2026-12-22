import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization
import Mathlib.CategoryTheory.Quotient

/-! The bounded homotopy category of the same native complexes used in
the first localization. Its arrows identify exactly native chain
homotopies, rather than imposing extra identifications by a larger
congruence. The cylindrical relation is expressed with h_i : A^(i+1)
to B^i to keep the two occurrences of the shift literal. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

def NativeHomotopic {A B : BoundedCoh R} (f g : Chain A.cochain B.cochain) : Prop :=
  ∃ H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i,
    ∀ i x, f.app (i+1) x - g.app (i+1) x =
      B.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x)

variable {A B C : BoundedCoh R}

theorem native_refl (f : Chain A.cochain B.cochain) :
    NativeHomotopic (A:=A) (B:=B) f f := by
  refine ⟨fun _ => 0, ?_⟩
  intro i x
  simp only [sub_self, LinearMap.zero_apply, map_zero, add_zero]

theorem native_symm {f g : Chain A.cochain B.cochain}
    (h : NativeHomotopic (A:=A) (B:=B) f g) : NativeHomotopic (A:=A) (B:=B) g f := by
  obtain ⟨H, hH⟩ := h
  refine ⟨fun i => -(H i), ?_⟩
  intro i x
  change g.app (i+1) x - f.app (i+1) x =
    B.cochain.d i (-(H i x)) + -(H (i+1) (A.cochain.d (i+1) x))
  rw [map_neg]
  calc
    _ = -(f.app (i+1) x - g.app (i+1) x) := by abel
    _ = _ := by rw [hH i x] <;> abel

theorem native_trans {f g l : Chain A.cochain B.cochain}
    (h : NativeHomotopic (A:=A) (B:=B) f g) (h' : NativeHomotopic (A:=A) (B:=B) g l) :
    NativeHomotopic (A:=A) (B:=B) f l := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨J, hJ⟩ := h'
  refine ⟨fun i => H i + J i, ?_⟩
  intro i x
  change f.app (i+1) x - l.app (i+1) x =
    B.cochain.d i (H i x + J i x) +
      (H (i+1) (A.cochain.d (i+1) x) + J (i+1) (A.cochain.d (i+1) x))
  rw [map_add]
  calc
    _ = (f.app (i+1) x - g.app (i+1) x) +
          (g.app (i+1) x - l.app (i+1) x) := by abel
    _ = _ := by rw [hH i x, hJ i x] <;> abel

theorem native_comp_left (u : Chain A.cochain B.cochain)
    {f g : Chain B.cochain C.cochain}
    (h : NativeHomotopic (A:=B) (B:=C) f g) :
    NativeHomotopic (A:=A) (B:=C) (Chain.comp f u) (Chain.comp g u) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨fun i => (H i).comp (u.app (i+1)), ?_⟩
  intro i x
  change f.app (i+1) (u.app (i+1) x) - g.app (i+1) (u.app (i+1) x) =
    C.cochain.d i (H i (u.app (i+1) x)) +
      H (i+1) (u.app (i+1+1) (A.cochain.d (i+1) x))
  simpa only [u.comm] using hH i (u.app (i+1) x)

theorem native_comp_right (v : Chain B.cochain C.cochain)
    {f g : Chain A.cochain B.cochain}
    (h : NativeHomotopic (A:=A) (B:=B) f g) :
    NativeHomotopic (A:=A) (B:=C) (Chain.comp v f) (Chain.comp v g) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨fun i => (v.app i).comp (H i), ?_⟩
  intro i x
  change v.app (i+1) (f.app (i+1) x) - v.app (i+1) (g.app (i+1) x) =
    C.cochain.d i (v.app i (H i x)) +
      v.app (i+1) (H (i+1) (A.cochain.d (i+1) x))
  rw [v.comm, ← map_sub, hH i x, map_add]

def homotopyRel (R : Type u) [CommRing R] : HomRel (BoundedCoh R) :=
  fun A B f g => NativeHomotopic (A:=A) (B:=B) f g

instance homotopyRel_congruence (R : Type u) [CommRing R] :
    Congruence (homotopyRel R) where
  equivalence := by
    intro A B
    refine ⟨?_, ?_, ?_⟩
    · intro f
      exact native_refl (A:=A) (B:=B) f
    · intro f g h
      exact native_symm (A:=A) (B:=B) h
    · intro f g l h h'
      exact native_trans (A:=A) (B:=B) h h'
  compLeft := by
    intro A B C u f g h
    exact native_comp_left (A:=A) (B:=B) (C:=C) u h
  compRight := by
    intro A B C f g v h
    exact native_comp_right (A:=A) (B:=B) (C:=C) v h

abbrev Kbounded (R : Type u) [CommRing R] := CategoryTheory.Quotient (homotopyRel R)

abbrev chainToKb (R : Type u) [CommRing R] : BoundedCoh R ⥤ Kbounded R :=
  CategoryTheory.Quotient.functor (homotopyRel R)

theorem chainToKb_map_eq_iff {A B : BoundedCoh R} (f g : A ⟶ B) :
    (chainToKb R).map f = (chainToKb R).map g ↔
        NativeHomotopic (A:=A) (B:=B) f g :=
  CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel R) f g

#print axioms native_comp_left
#print axioms native_comp_right
#print axioms homotopyRel_congruence
#print axioms chainToKb_map_eq_iff
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
