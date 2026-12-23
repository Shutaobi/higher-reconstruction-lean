import HigherReconstruction.D5GeoPointEquation
import HigherReconstruction.CompletedDiagonalOperators
import HigherReconstruction.HHPeriodTakahashi

/-! The actual four-variable H_c, with the ordered divideTail coefficients.
The first theorem is over the power-series ring; the second stage works on
the selected quotient representative, not on the residue field as an MCM
module. No hypothesis on an isolated singularity is used. -/

noncomputable section
set_option autoImplicit false

namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HigherReconstruction.CompletedDiagonalOperators

def originalResidueCoordinateDual22 (K : Type) [Field K] :
    Module.Dual (S K) (Formal.V → S K) :=
  (MvPowerSeries.X Formal.V.t : S K) • LinearMap.proj Formal.V.t +
  (MvPowerSeries.X Formal.V.y : S K) • LinearMap.proj Formal.V.y +
  (MvPowerSeries.X Formal.V.z : S K) • LinearMap.proj Formal.V.z +
  (MvPowerSeries.X Formal.V.x : S K) • LinearMap.proj Formal.V.x

def originalResidueUnitVector22 (K : Type) [Field K] (i j : Formal.V) : S K :=
  if j = i then 1 else 0

private theorem coord_at_basis22 (K : Type) [Field K] (i : Formal.V) :
    originalResidueCoordinateDual22 K (originalResidueUnitVector22 K i) =
      MvPowerSeries.X i := by
  let e := originalResidueUnitVector22 K i
  change (MvPowerSeries.X Formal.V.t : S K) * e .t + MvPowerSeries.X Formal.V.y * e .y +
    MvPowerSeries.X Formal.V.z * e .z + MvPowerSeries.X Formal.V.x * e .x = _
  dsimp only [e, originalResidueUnitVector22]
  cases i <;> simp

def originalHcKoszulDifferential22 {K : Type} [Field K] (c : K) :
    Ops (S K) (Formal.V → S K) :=
  factorization (originalResidueCoordinateDual22 K)
    (fun i => OrdinaryFamilyJet.divideTail i (H_c c))

/-- Both the equation and all four nullhomotopies use the same H_c.
Every coefficient of its exterior multiplication part is in the maximal ideal. -/
theorem originalHcKoszulFourWedges22 {K : Type} [Field K] [CharZero K] (c : K) :
    originalHcKoszulDifferential22 c * originalHcKoszulDifferential22 c = scalar (H_c c) ∧
    (∀ i : Formal.V,
      originalHcKoszulDifferential22 c * wedge (originalResidueUnitVector22 K i) +
      wedge (originalResidueUnitVector22 K i) * originalHcKoszulDifferential22 c =
        scalar (MvPowerSeries.X i)) ∧
    (∀ i : Formal.V, OrdinaryFamilyJet.divideTail i (H_c c) ∈ Singular.ordinary K) := by
  let a := originalResidueCoordinateDual22 K
  let q : Formal.V → S K := fun i => OrdinaryFamilyJet.divideTail i (H_c c)
  have pairing : a q = H_c c := by
    change (MvPowerSeries.X Formal.V.t : S K) * q .t + MvPowerSeries.X Formal.V.y * q .y +
      MvPowerSeries.X Formal.V.z * q .z + MvPowerSeries.X Formal.V.x * q .x = _
    exact (OrdinaryFamilyJet.ordinary_coordinate_division _ (QuotientLift.H_c_constant_zero c)).symm
  refine ⟨?_, ?_, ?_⟩
  · change factorization a q * factorization a q = _
    rw [factorization_square, pairing]
  · intro i
    let e := originalResidueUnitVector22 K i
    have h := delta_wedge a q e
    rw [delta_apply, parity_wedge,
      show (-wedge e : Ops (S K) (Formal.V → S K)) * factorization a q =
        -(wedge e * factorization a q) from LinearMap.ext (fun _ => rfl), sub_neg_eq_add] at h
    change factorization a q * wedge e + wedge e * factorization a q = _
    exact h.trans (congrArg (fun r : S K => scalar (V := Formal.V → S K) r) (coord_at_basis22 K i))
  · intro i
    have ho := OrdinaryFamilyJet.order_ordinary (QuotientLift.H_c_in_m2 c)
    have h := OrdinaryFamilyJet.ordinary_order (OrdinaryFamilyJet.divideTail_order (n := 1) i ho)
    simpa only [pow_one] using h

end HigherReconstruction.D5Contact.Formal.Geometry.First

#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcKoszulFourWedges22
