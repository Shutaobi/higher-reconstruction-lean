import HigherReconstruction.OddRoofDRTargetInvariant
import HigherReconstruction.OddRoofDRFiniteCoproduct

/-! The actual finite Taylor lift lands in the direct sum of graded
permutation-fixed output tensors, not just an abstract family of maps. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.FixedRange
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open TargetAction TargetInvariant CutFactor
open scoped TensorProduct DirectSum Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

def fixed (P : Palette k I) (W m : ℕ) : Submodule k (OutTensor (k:=k) P W m) where
  carrier := { x | ∀ ρ, (outSigned P W m).act ρ x = x }
  zero_mem' := fun ρ => map_zero _
  add_mem' := by
    intro x y hx hy ρ
    rw [map_add,hx ρ,hy ρ]
  smul_mem' := by
    intro r x hx ρ
    rw [map_smul,hx ρ]

variable {P : Palette k I} {W n : ℕ}
  (T : Series P W) (rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)

def intoFixed (m : ℕ) :
    Mixed.sourceTensor k I W rate →ₗ[k] fixed P W m :=
  (Mixed.assemble T rate hr m).codRestrict _ (by
    intro x ρ
    exact LinearMap.congr_fun (mixed_invariant T rate hr ρ) x)

theorem fixed_read (m : ℕ) (x : Mixed.sourceTensor k I W rate) :
    (intoFixed T rate hr m x).val = Mixed.assemble T rate hr m x := rfl

def finiteLift : Mixed.sourceTensor k I W rate →ₗ[k] ⨁ m : ℕ, ↥(fixed P W m) :=
  ∑ j : Fin (n+1), (DirectSum.lof k ℕ (fun m => ↥(fixed P W m)) j.val).comp
    (intoFixed T rate hr j.val)

theorem finite_read (m : ℕ) (x : Mixed.sourceTensor k I W rate) :
    DirectSum.component k ℕ (fun m => ↥(fixed P W m)) m (finiteLift T rate hr x) =
      intoFixed T rate hr m x := by
  simp only [finiteLift,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
  by_cases h : m ≤ n
  · let j : Fin (n+1) := ⟨m,Nat.lt_succ_of_le h⟩
    rw [sum_eq_single j]
    · exact DirectSum.component.lof_self k _ _
    · intro i _ hi
      rw [DirectSum.component.of]
      exact dif_neg (fun e => hi (Fin.ext e))
    · simp
  · have zero : intoFixed T rate hr m x = 0 := by
      apply Subtype.ext
      rw [fixed_read,Mixed.no_long T rate hr m (Nat.lt_of_not_ge h)]
      rfl
    rw [zero]
    apply sum_eq_zero
    intro i _
    rw [DirectSum.component.of]
    have hi : i.val ≠ m := fun e => h (e ▸ Nat.le_of_lt_succ i.is_lt)
    exact dif_neg hi

theorem finite_core_read [CharZero k] (h : Swap T) (hn : 0 < n) (x : Mixed.sourceTensor k I W rate) :
    core (P:=P) (W:=W)
        (DirectSum.component k ℕ (fun m => ↥(fixed P W m)) 1 (finiteLift T rate hr x)).val =
      Mixed.totalTaylor T rate hr x := by
  rw [finite_read,fixed_read]
  exact LinearMap.congr_fun (Mixed.assemble_core T rate hr h hn) x

theorem finite_split_read (l r : ℕ) (x : Mixed.sourceTensor k I W rate) :
    OrderedSplit.out P W l r
        (DirectSum.component k ℕ (fun m => ↥(fixed P W m)) (l+r) (finiteLift T rate hr x)).val =
      mixedCoproduct T rate hr l r x := by
  rw [finite_read,fixed_read]
  exact LinearMap.congr_fun (mixed_finite_coproduct T rate hr l r) x

#print axioms fixed_read
#print axioms finite_read
#print axioms finite_core_read
#print axioms finite_split_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.FixedRange
