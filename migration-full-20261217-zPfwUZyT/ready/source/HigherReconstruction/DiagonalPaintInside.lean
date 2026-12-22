import HigherReconstruction.DiagonalPaintSlots

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


/-- The interior Hochschild faces are linear in the test cochain. -/
theorem inside_lin (W : Prism.Odd D) (s i : Bool) (w : Prism.Path k A)
    (f : L k A → Prism.Path k A → L k A) (h : ∀ v, Lin (fun a => f a v)) :
    Lin (fun a => inside W s i (f a) w) := by
  induction w generalizing f i with
  | nil => exact Lin.zero
  | cons p w ih =>
    rcases p with ⟨b,j⟩
    simp only [inside_cons]
    apply Lin.plus
    · apply Lin.plus
      · exact (h _).neg
      · cases s <;> cases w <;> first | exact Lin.zero | exact h _
    · exact ih j _ fun v => h ((parityX g b,j)::v)

variable (W : Prism.Odd D) (s i : Bool) {f : Prism.Path k A → L k A}

theorem inside_first (h : Slots f) (j : Bool) (v : Prism.Path k A) :
    Lin (fun a => inside W s i f ((a,j)::v)) := by
  simp only [inside_cons]
  apply Lin.plus
  · apply Lin.plus
    · apply Lin.neg
      apply Lin.comp (h [] v j)
      cases s
      · exact lin _
      · exact shear_lin W i j
    · cases s with
      | true => exact Lin.zero
      | false =>
        cases v with
        | nil => exact Lin.zero
        | cons b w =>
          rcases b with ⟨b,l⟩
          exact (h [] w l).comp ((lin (D.mul.flip b)).comp (parity_lin k g))
  · apply inside_lin
    exact fun w => (h [] w j).comp (parity_lin k g)

theorem Slots.after (h : Slots f) (p : L k A × Bool) : Slots (fun u => f (p::u)) :=
  fun u v i => h (p::u) v i

theorem inside_slots (h : Slots f) : Slots (inside W s i f) := by
  intro u v l
  induction u generalizing i f with
  | nil => exact inside_first W s i h l v
  | cons p u ih =>
    rcases p with ⟨b,j⟩
    simp only [List.cons_append,inside_cons]
    apply Lin.plus
    · apply Lin.plus
      · exact (h (_::u) v l).neg
      · cases s with
        | true => exact Lin.zero
        | false =>
          cases u with
          | nil => exact (h [] v l).comp (lin (D.mul (parityX g b)))
          | cons p u =>
            rcases p with ⟨a,k'⟩
            exact h ((D.mul (parityX g b) a,k')::u) v l
    · exact ih j (h.after _)

#print axioms inside_lin
#print axioms inside_slots
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
