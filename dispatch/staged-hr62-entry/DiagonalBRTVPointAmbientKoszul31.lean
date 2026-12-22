import HigherReconstruction.DiagonalBRTVFoldPointPieces31

/-! Regrade the same pure ambient contraction by negative exterior
cardinality, without folding by parity. The degree-n part is exactly
the span in the original exterior basis restricted to cardinality -n,
expressed by the actual vanishing of its other coordinates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open DiagonalMixed DiagonalWeights DiagonalRect DiagonalCurved ExteriorFiniteBasis
open DiagonalTower PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable (k I : Type u) [Field k] [Fintype I]

abbrev PointAmbientExterior31 := Ext (P k I) (I → P k I)

abbrev pointAmbientContract31 : Module.End (P k I) (PointAmbientExterior31 k I) :=
  contract (rowAll (fun i : I => (X i : P k I)))

theorem pointAmbientContract31_slot (i j : Leg I) (h : len I i + 1 ≠ len I j) :
    coeffs (pointAmbientContract31 k I) i j = 0 := by
  have hz := pointContract31_slot (k:=k) (I:=I) i j h
  rw [pointContract31_coeff] at hz
  have hz₀ := congrArg (fun c : Target k I => c 0) hz
  simpa only [AddMonoidAlgebra.single_apply, if_pos rfl, Finsupp.zero_apply] using hz₀

def pointKoszulSlab31 (n : ℤ) : Submodule (P k I) (PointAmbientExterior31 k I) where
  carrier := {x | ∀ i : Leg I, len I i+n ≠ 0 → (exteriorPiBasis (P k I) I).repr x i = 0}
  zero_mem' := by intro i _; rw [map_zero, Finsupp.zero_apply]
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add, Finsupp.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul, Finsupp.smul_apply, hx i hi, smul_zero]

theorem pointKoszulSlab31_contract_mem (n : ℤ) (x : PointAmbientExterior31 k I)
    (hx : x ∈ pointKoszulSlab31 k I n) :
    pointAmbientContract31 k I x ∈ pointKoszulSlab31 k I (n+1) := by
  classical
  intro i hi
  change (exteriorPiBasis (P k I) I).repr (pointAmbientContract31 k I x) i = 0
  conv_lhs => rw [← (exteriorPiBasis (P k I) I).sum_repr x]
  rw [map_sum, map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, map_smul, Finsupp.smul_apply]
  change (exteriorPiBasis (P k I) I).repr x j • coeffs (pointAmbientContract31 k I) i j = 0
  by_cases hj : len I j+n=0
  · have hs : len I i+1 ≠ len I j := by
      intro eq
      exact hi (by omega)
    rw [pointAmbientContract31_slot k I i j hs, smul_zero]
  · have hz : (exteriorPiBasis (P k I) I).repr x j = 0 := hx j hj
    rw [hz, zero_smul]

def pointKoszulSlab31_d (n : ℤ) : pointKoszulSlab31 k I n →ₗ[P k I] pointKoszulSlab31 k I (n+1) :=
  ((pointAmbientContract31 k I).domRestrict (pointKoszulSlab31 k I n)).codRestrict _
    (fun x => pointKoszulSlab31_contract_mem k I n x.val x.property)

def pointAmbientKoszul31 : Cochain.{u,u} (P k I) where
  X n := pointKoszulSlab31 k I n
  d := pointKoszulSlab31_d k I
  dd := by
    intro n x
    apply Subtype.ext
    change pointAmbientContract31 k I (pointAmbientContract31 k I x.val) = 0
    exact DFunLike.congr_fun (contract_sq (rowAll (fun i : I => (X i : P k I)))) x.val

#print axioms pointAmbientContract31_slot
#print axioms pointKoszulSlab31_contract_mem
#print axioms pointAmbientKoszul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
