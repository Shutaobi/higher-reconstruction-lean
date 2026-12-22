import HigherReconstruction.HHBarCharPath

/-! The twist condition is derived from the strict cocycle equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}


def Odd.ofStrict {x : L k A} (h : put g 0 x ∈ D.bar.cycles 0) : Odd D := by
  have hh := (DG.strict_iff D.presentation _ _).mp h
  have ha := hh.2.2
  refine ⟨x,hh.1,hh.2.1,fun a => ?_⟩
  induction a using letter_ind with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,hu,hv,map_add,map_add,LinearMap.add_apply]
  | smul r i h =>
    rw [map_smul,h,map_smul,map_smul,LinearMap.smul_apply]
  | basis i =>
    rw [theta_grade _ (atom_grade g i),map_smul,LinearMap.smul_apply]
    exact ha i

theorem Odd.cycle_ofStrict {x : L k A} (h : put g 0 x ∈ D.bar.cycles 0) :
    (Odd.ofStrict h).cycle = ⟨put g 0 x,h⟩ := rfl

#print axioms Odd.ofStrict
#print axioms Odd.cycle_ofStrict
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
