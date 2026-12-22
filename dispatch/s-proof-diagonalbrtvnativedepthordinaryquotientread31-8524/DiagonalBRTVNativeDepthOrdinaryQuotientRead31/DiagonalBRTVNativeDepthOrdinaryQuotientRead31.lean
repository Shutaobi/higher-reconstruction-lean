import HigherReconstruction.FCDrop
import HigherReconstruction.DiagonalBRTVNativeFibreBaseDepthStacks090R31

/-! The native tail-first regularity criterion reads as ordinary
successive multiplication on the same ideal quotients (Stacks 00LF).
For the first element in the literal affine fibre, the new quotient
is exactly the original Hyp F. No existence of a longer list is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth

universe u

theorem weak_cons_iff_idealQuotient_mulInjective31 {S : Type u} [CommRing S]
    (x : S) (l : List S) :
    Weak S (x :: l) ↔ Weak S l ∧
      Function.Injective (fun a : S ⧸ ideal l => Ideal.Quotient.mk (ideal l) x * a) := by
  change (Weak S l ∧ ∀ y : S, x • y ∈ part l S → y ∈ part l S) ↔ _
  simp only [scalar l, smul_eq_mul]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    intro a b eq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    dsimp only at eq
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at eq
    exact Ideal.Quotient.eq.mpr (h (a - b) eq)
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    intro y hy
    have hx : Ideal.Quotient.mk (ideal l) (x * y) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [map_mul] at hx
    have hz : Ideal.Quotient.mk (ideal l) x * Ideal.Quotient.mk (ideal l) y =
        Ideal.Quotient.mk (ideal l) x * 0 := hx.trans (mul_zero _).symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h hz)

theorem regular_cons_iff_idealQuotient31 {S : Type u} [CommRing S]
    (x : S) (l : List S) :
    Regular S (x :: l) ↔ (Weak S l ∧
      Function.Injective (fun a : S ⧸ ideal l => Ideal.Quotient.mk (ideal l) x * a)) ∧
      (∃ z : S ⧸ ideal (x :: l), z ≠ 0) := by
  unfold Regular
  rw [weak_cons_iff_idealQuotient_mulInjective31]
  constructor
  · rintro ⟨hw, y, hy⟩
    have hmem : y ∉ ideal (x :: l) := by simpa only [scalar (x :: l)] using hy
    refine ⟨hw, Ideal.Quotient.mk (ideal (x :: l)) y, ?_⟩
    exact fun hz => hmem (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  · rintro ⟨hw, z, hz⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨hw, y, ?_⟩
    intro hy
    apply hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [scalar (x :: l)] using hy

#print axioms weak_cons_iff_idealQuotient_mulInjective31
#print axioms regular_cons_iff_idealQuotient31
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian FiniteQuotient.Recognition.Periodic

universe u

theorem actualNativeFibreFirstRegular_idealQuotient31
    {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F) (a : Affine F) :
    Function.Injective (fun z : P k I ⧸ Depth.ideal ([] : List (P k I)) =>
      Ideal.Quotient.mk (Depth.ideal ([] : List (P k I))) F * z) ∧
    (∃ z : Hyp F, z ≠ 0) := by
  have h := (Depth.regular_cons_iff_idealQuotient31 F []).mp
    (actualAmbientEquation_singletonRegular31 a (actualNativeFibreEquation_memAmbientMaximal31 s))
  have hI : Depth.ideal ([F] : List (P k I)) = Ideal.span ({F} : Set (P k I)) := by
    change (⊥ : Ideal (P k I)) ⊔ Ideal.span ({F} : Set (P k I)) =
      Ideal.span ({F} : Set (P k I))
    rw [bot_sup_eq]
  have hz := h.2
  rw [hI] at hz
  exact ⟨h.1.2, hz⟩

#print axioms actualNativeFibreFirstRegular_idealQuotient31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
