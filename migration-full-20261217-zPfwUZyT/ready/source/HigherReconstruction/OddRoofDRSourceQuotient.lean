import HigherReconstruction.OddRoofDRFixedRange
import HigherReconstruction.OddRoofNormOrbit

/-! The original signed source coinvariants at a uniform positive rate,
with the unnormalized orbit-sum / single factorial comparison. -/
noncomputable section
set_option maxHeartbeats 600000
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.SourceQuotient
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open TargetAction FixedRange
open scoped TensorProduct DirectSum Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {P : Palette k I} {W n : ℕ}
  (T : Series P W) (rate : ℤ) (hr : 1 ≤ rate)

abbrev Source (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) (rate : ℤ) :=
  TargetAction.Tensor (k:=k) (Mixed.Grade k I W rate) n

def sourceAction (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) (rate : ℤ) :
    RightAction k (Equiv.Perm (Fin n)) (Source k I W n rate) :=
  signed (k:=k) (Mixed.Grade k I W rate) n

theorem assemble_unchanged (m : ℕ) (ρ : Equiv.Perm (Fin n)) :
    (Mixed.assemble T (fun _ : Fin n => rate) (fun _ => hr) m).comp
        ((sourceAction k I W n rate).act ρ) =
      Mixed.assemble T (fun _ => rate) (fun _ => hr) m := by
  apply Mixed.mixed_ext
  intro d x
  rw [LinearMap.comp_apply]
  have act_read :
      (sourceAction k I W n rate).act ρ (Mixed.pureInput (fun _ => rate) d x) =
        HigherReconstruction.OddRoof.DiscChart.Weight.χ k
          (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.inversions d ρ) •
          Mixed.pureInput (fun _ => rate) (d ∘ ρ) (fun i => x (ρ i)) :=
    act_at (Mixed.Grade k I W rate) ρ d x
  rw [act_read,map_smul,Mixed.assemble_at,Mixed.assemble_at]
  exact (fold_rotate T d (fun _ => rate) (fun _ => hr) m ρ x).symm

theorem finiteLift_unchanged (ρ : Equiv.Perm (Fin n)) (x : Source k I W n rate) :
    finiteLift T (fun _ => rate) (fun _ => hr) ((sourceAction k I W n rate).act ρ x) =
      finiteLift T (fun _ => rate) (fun _ => hr) x := by
  apply DirectSum.ext_component k
  intro m
  rw [finite_read,finite_read]
  apply Subtype.ext
  simp only [fixed_read]
  exact LinearMap.congr_fun (assemble_unchanged T rate hr m ρ) x

theorem fixed_unchanged (m : ℕ) (ρ : Equiv.Perm (Fin n)) (x : Source k I W n rate) :
    intoFixed T (fun _ => rate) (fun _ => hr) m ((sourceAction k I W n rate).act ρ x) =
      intoFixed T (fun _ => rate) (fun _ => hr) m x := by
  apply Subtype.ext
  simp only [fixed_read]
  exact LinearMap.congr_fun (assemble_unchanged T rate hr m ρ) x

variable [CharZero k]

def fromCoinvariants (m : ℕ) :
    (Source k I W n rate ⧸ Action.differences (sourceAction k I W n rate)) →ₗ[k] fixed P W m :=
  Action.descend (A:=fixed P W m) (sourceAction k I W n rate)
    (intoFixed T (fun _ : Fin n => rate) (fun _ => hr) m) (fixed_unchanged T rate hr m)

omit [CharZero k] in
theorem coinvariant_representative (m : ℕ) (x : Source k I W n rate) :
    fromCoinvariants T rate hr m ((Action.differences (sourceAction k I W n rate)).mkQ x) =
      intoFixed T (fun _ => rate) (fun _ => hr) m x := rfl

def fromInvariant (m : ℕ) :
    Action.stable (sourceAction k I W n rate) →ₗ[k] fixed P W m :=
  Action.corestrict (A:=fixed P W m) (sourceAction k I W n rate)
    (intoFixed T (fun _ : Fin n => rate) (fun _ => hr) m) (fixed_unchanged T rate hr m)

/-- This normalization occurs only when the input is already an invariant
tensor. The coinvariant representative formula has no extra factorial. -/
theorem invariant_factorial (m : ℕ) (x : Action.stable (sourceAction k I W n rate)) :
    fromInvariant T rate hr m x =
      ((n.factorial : k)⁻¹) • intoFixed T (fun _ => rate) (fun _ => hr) m x.val := by
  simpa only [fromInvariant,Fintype.card_perm,Fintype.card_fin] using
    Action.corestrict_fixed (A:=fixed P W m) (sourceAction k I W n rate)
      (intoFixed T (fun _ : Fin n => rate) (fun _ => hr) m) (fixed_unchanged T rate hr m) x

#print axioms assemble_unchanged
#print axioms finiteLift_unchanged
#print axioms coinvariant_representative
#print axioms invariant_factorial
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.SourceQuotient
