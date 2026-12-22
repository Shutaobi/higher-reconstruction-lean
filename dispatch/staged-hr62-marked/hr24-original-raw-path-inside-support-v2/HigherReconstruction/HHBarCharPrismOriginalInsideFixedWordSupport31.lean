import HigherReconstruction.HHBarCharProbes
import HigherReconstruction.HHBarCharPairCycle

/-! Support only for the existing original raw inside face. A finite
number of original tagged paths, after fixing a word, determines its
tail; this is not native signed comparison or a bound uniform in words. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

namespace Prism
variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

theorem originalInside_finite_on_fixed_word31 (W : Odd D) (s i : Bool) (w : Path k A)
    (F : ℕ → Path k A → L k A)
    (hF : ∀ v, ∃ K : ℕ, ∀ r ≥ K, F r v = 0) :
    ∃ K : ℕ, ∀ r ≥ K, inside W s i (F r) w = 0 := by
  induction w generalizing i F with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    let G (r : ℕ) (v : Path k A) : L k A := F r ((parityX g a, j) :: v)
    have hG : ∀ v, ∃ K : ℕ, ∀ r ≥ K, G r v = 0 :=
      fun v => hF ((parityX g a, j) :: v)
    obtain ⟨K₁, h₁⟩ := ih j G hG
    let v₀ : Path k A := ((if s then W.shear i j a else D.d a), j) :: w
    obtain ⟨K₀, h₀⟩ := hF v₀
    let M (r : ℕ) : L k A :=
      if s then 0 else match w with
        | [] => 0
        | (b, l) :: v => F r ((D.mul (parityX g a) b, l) :: v)
    have hM : ∃ K : ℕ, ∀ r ≥ K, M r = 0 := by
      cases s with
      | true => exact ⟨0, fun _ _ => rfl⟩
      | false =>
        cases w with
        | nil => exact ⟨0, fun _ _ => rfl⟩
        | cons y v =>
          rcases y with ⟨b, l⟩
          exact hF ((D.mul (parityX g a) b, l) :: v)
    obtain ⟨K₂, h₂⟩ := hM
    refine ⟨max K₀ (max K₁ K₂), ?_⟩
    intro r hr
    have hTail : max K₁ K₂ ≤ r := (Nat.le_max_right K₀ _).trans hr
    have hFace : inside W s i (F r) ((a, j) :: w) = -F r v₀ + M r + inside W s j (G r) w := by
      cases s with
      | true => exact inside_cons W true i j (F r) a w
      | false =>
        cases w with
        | nil => exact inside_cons W false i j (F r) a []
        | cons y v =>
          rcases y with ⟨b, l⟩
          exact inside_cons W false i j (F r) a ((b, l) :: v)
    rw [hFace]
    simp only [h₀ r ((Nat.le_max_left K₀ _).trans hr),
      h₂ r ((Nat.le_max_right K₁ K₂).trans hTail),
      h₁ r ((Nat.le_max_left K₁ K₂).trans hTail), neg_zero, add_zero]

theorem originalRelativeInside_finite_on_fixed_word31 {p : ℤ} {W : Odd D} (z : Relative W p)
    (s i : Bool) (w : Path k A) :
    ∃ K : ℕ, ∀ r ≥ K, inside W s i (ev (z.co r) i) w = 0 :=
  originalInside_finite_on_fixed_word31 W s i w (fun r => ev (z.co r) i) (z.finite i)

#print axioms originalInside_finite_on_fixed_word31
#print axioms originalRelativeInside_finite_on_fixed_word31

end Prism
end HigherReconstruction.Characteristic.DiagonalBar
