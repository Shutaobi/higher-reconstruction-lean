import HigherReconstruction.HRFormsChain
import HigherReconstruction.HRFormsCompleted
import HigherReconstruction.OddRoofDRWindows

/-! Horizontal differential exactly on the unmodified quotients used
in the existing interval and component calculations. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable (P : Palette k I) (W : ℕ)

def hochChain : HRForms.Chain k where
  G := arrays P W
  δ p j := IntervalQuotient.d P .even (W:ℤ) (p+1) j
  lower := by
    intro p i j h x
    obtain ⟨u,rfl⟩ := (layer P .even (W:ℤ) (p+1) j).mkQ_surjective x
    rfl
  square := by
    intro p m x
    obtain ⟨u,rfl⟩ := (layer P .even (W:ℤ) (p+1) m).mkQ_surjective x
    have h : IntervalQuotient.D P .even (W:ℤ) (p+1+1)
        (IntervalQuotient.D P .even (W:ℤ) (p+1) u) = 0 :=
      Subtype.ext (tail_square P u.property)
    change IntervalQuotient.cut P .even (W:ℤ) (p+1+1+1) m
      (IntervalQuotient.D P .even (W:ℤ) (p+1+1)
        (IntervalQuotient.D P .even (W:ℤ) (p+1) u)) = 0
    rw [h,map_zero]

#print axioms hochChain

theorem hoch_pure (p : ℤ) (n m : ℕ) (x : Pos P .even (W:ℤ) (p+1)) (a : Forms k n) :
    let C := hochChain P W
    (C.horizontal p (Forms k n)
      ((C.G p).pureSection (fun j => IntervalQuotient.cut P .even (W:ℤ) (p+1) j x)
        (fun _ _ _ => rfl) a)).val m =
      IntervalQuotient.cut P .even (W:ℤ) (p+1+1) m
        (IntervalQuotient.D P .even (W:ℤ) (p+1) x) ⊗ₜ[k] a := rfl

theorem hoch_signed (p : ℤ) (n : ℕ) (x : (arrays P W p).Limit (Forms k n)) :
    let C := hochChain P W
    C.horizontal (p+1) (Forms k n) (C.horizontal p (Forms k n) x) = 0 ∧
      C.verticalPart p n (C.verticalPart p n x) = 0 ∧
      C.horizontal p (Forms k n) (C.verticalPart p n x) +
        C.verticalPart (p+1) n (C.horizontal p (Forms k n) x) = 0 := by
  intro C
  exact ⟨C.horizontal_sq p x,C.vertical_sq p x,C.anti p x⟩

#print axioms hoch_pure
#print axioms hoch_signed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
