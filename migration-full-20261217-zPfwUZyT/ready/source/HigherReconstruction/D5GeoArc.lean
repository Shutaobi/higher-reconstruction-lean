import HigherReconstruction.D5GeoScaling
import Mathlib.Data.Fin.VecNotation

/-!
# The only identically zero D₅ root on ξ(c)

The argument is in K[[t]] itself. Lead vectors distinguish all
coordinates and all opposites except the first pair. Root indices
here are zero-based.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

open Singular GenericDoubleRoot

def cartanArc {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) : Vec A :=
  ![b1 η T c,b2 η T c,b3 η T c,b4 η T c,b5 η T c]

def diskArc (c : K) : Vec (Base K) := cartanArc PowerSeries.C PowerSeries.X c

def α : Vec ℤ := ![1,-1,2,3,4]

theorem α_distinct : ∀ i j, i ≠ j → α i ≠ α j := by decide

def highest (i j : Index) : Prop := (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)

theorem α_opposite : ∀ i j, α i = -α j → highest i j := by unfold highest;decide

theorem root_lead (c : K) (a b d e f : ℤ) :
    PowerSeries.coeff 2 (rootCore PowerSeries.C PowerSeries.X c a b d e f) = (a:K) := by
  have hm (u : Base K) : PowerSeries.coeff 2 (PowerSeries.X^2*u) = PowerSeries.coeff 0 u := by
    simpa using PowerSeries.coeff_X_pow_mul u 2 0
  rw [rootCore,hm]
  simp [arcCore]

theorem leading (c : K) (i : Index) : PowerSeries.coeff 2 (diskArc c i) = (α i:K) := by
  fin_cases i <;> exact root_lead c _ _ _ _ _

variable [CharZero K]

theorem distinct (c : K) (i j : Index) (hne : i ≠ j) : diskArc c i ≠ diskArc c j := by
  intro e
  have h := congrArg (PowerSeries.coeff 2) e
  rw [leading,leading] at h
  exact α_distinct i j hne (Int.cast_injective h)

theorem opposite (c : K) (i j : Index) : diskArc c i = -diskArc c j ↔ highest i j := by
  constructor
  · intro e
    have h := congrArg (PowerSeries.coeff 2) e
    rw [map_neg,leading,leading,← Int.cast_neg] at h
    exact α_opposite i j (Int.cast_injective h)
  · have hz : diskArc c 1 = -diskArc c 0 := by
      change b2 PowerSeries.C PowerSeries.X c = -b1 PowerSeries.C PowerSeries.X c
      exact b2_neg _ _ _
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [hz,neg_neg]
    · exact hz

theorem unique_mirror (c : K) (i j : Index) (hne : i ≠ j) :
    (diskArc c i - diskArc c j = 0 ↔ False) ∧
    (diskArc c i + diskArc c j = 0 ↔ highest i j) := by
  rw [sub_eq_zero,add_eq_zero_iff_eq_neg,opposite]
  exact ⟨iff_false_intro (distinct c i j hne),Iff.rfl⟩


end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
