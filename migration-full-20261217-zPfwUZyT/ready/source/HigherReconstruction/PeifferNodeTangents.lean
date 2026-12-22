import HigherReconstruction.PeifferNodeResidualAxes

/-! # The logarithmic directions of w²+yz have zero transverse first jet

Pull a derivative through the *specified* coordinate isomorphism before taking its
residue. Thus the argument does not require a formal chain rule or a hypothesis
on what the isomorphism does to the linear coordinates. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalSeriesPartial FormalShiftDerivatives FormalCoordinateErasure
universe u
variable {k : Type u} [Field k]
abbrev Series (k : Type u) [Field k] := MvPowerSeries (Axes k) k
variable (e : Series k ≃ₐ[k] Series k) (i : Axes k)

def field : Series k →+ Series k where
  toFun x := e.symm (coordDeriv (R:=k) i (e x))
  map_zero' := by simp
  map_add' x y := by simp

theorem field_mul (x w : Series k) :
    field e i (x*w) = x * field e i w + w * field e i x := by
  simp [field,Derivation.leibniz,smul_eq_mul]

theorem field_C (a : k) : field e i (C a) = 0 := by
  change e.symm (coordDeriv (R:=k) i (e (algebraMap k (Series k) a))) = 0
  rw [e.commutes, Derivation.map_algebraMap, map_zero]

theorem field_X (j : Axes k) :
    field e i (e.symm (X j)) = if i=j then 1 else 0 := by
  simp [field,coord_X,apply_ite e.symm]

theorem logarithmic {u g : Series k} {U : Finset (Axes k)}
    (hu : IsUnit u) (rel : e (quad k) = u*g) (omitG : erase U g = g) (hi : i ∈ U) :
    ∃ a : Series k, field e i (quad k) = a * quad k := by
  obtain ⟨v,rfl⟩ := hu
  refine ⟨e.symm (coordDeriv (R:=k) i (v : Series k) * (↑v⁻¹ : Series k)), ?_⟩
  apply e.injective
  change e (e.symm _) = _
  rw [e.apply_symm_apply, map_mul, e.apply_symm_apply, rel, Derivation.leibniz,
    Characteristic.K.free_derivative omitG hi, smul_zero, zero_add, smul_eq_mul,
    mul_assoc, ←mul_assoc (↑v⁻¹ : Series k), Units.inv_mul, one_mul, mul_comm]

variable [CharZero k]

theorem transverse (h : ∃ a : Series k, field e i (quad k) = a * quad k) :
    constantCoeff (field e i (X (y k))) = 0 ∧
    constantCoeff (field e i (X (z k))) = 0 ∧
    constantCoeff (field e i (X (sq k))) = 0 := by
  obtain ⟨a,ha⟩ := h
  rw [quad,map_add,field_mul,field_mul] at ha
  have eq (j : Axes k) := congrArg (fun x : Series k =>
    constantCoeff (coordDeriv (R:=k) j x)) ha
  have h₁ := eq (z k)
  have h₂ := eq (y k)
  have h₃ := eq (sq k)
  simp [Derivation.leibniz,smul_eq_mul,coord_X,y,z,sq] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

#print axioms logarithmic
#print axioms transverse
end HigherReconstruction.ResidueDual.Node.Chart

