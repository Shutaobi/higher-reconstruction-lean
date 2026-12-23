import HigherReconstruction.PaperJoins.Sec081D5OriginalResidueKoszulFourWedges
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The literal empty-row / singleton-column coefficient of the existing
four-variable PV operator, before and after reduction by the same H_c.
No parity-basis equivalence and no matrix-entry comparison are assumed. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HigherReconstruction.CompletedDiagonalOperators
open scoped TensorProduct

abbrev originalPVEmptyRead22 (K : Type) [Field K] :
    Ext (S K) (Formal.V → S K) →ₐ[S K] S K :=
  ExteriorAlgebra.algebraMapInv

/-- Exterior degree zero of δ on the singleton {i} is the original variable i. -/
theorem originalHcPVEmptySingleton22 {K : Type} [Field K] [CharZero K] (c : K)
    (i : Formal.V) :
    originalPVEmptyRead22 K
      (originalHcKoszulDifferential22 c
        (ExteriorAlgebra.ι (S K) (originalResidueUnitVector22 K i))) = MvPowerSeries.X i := by
  let e := originalResidueUnitVector22 K i
  let D := originalHcKoszulDifferential22 c
  let π := originalPVEmptyRead22 K
  have zero₁ : π (ExteriorAlgebra.ι (S K) e) = 0 := by
    simp [π, ExteriorAlgebra.algebraMapInv]
  have unitRead (r : S K) : π ((scalar r : Ops (S K) (Formal.V → S K)) 1) = r := by
    calc
      _ = π (r • (1 : Ext (S K) (Formal.V → S K))) := congrArg π (scalar_apply r 1)
      _ = π (algebraMap (S K) (Ext (S K) (Formal.V → S K)) r) :=
        congrArg π (Algebra.algebraMap_eq_smul_one r).symm
      _ = r := ExteriorAlgebra.algebraMap_leftInverse (Formal.V → S K) r
  have h := congrArg (fun v => π v) (LinearMap.congr_fun
    ((originalHcKoszulFourWedges22 c).2.1 i) (1 : Ext (S K) (Formal.V → S K)))
  change π (D (ExteriorAlgebra.ι (S K) e * 1) + ExteriorAlgebra.ι (S K) e * D 1) =
    π ((scalar (MvPowerSeries.X i) : Ops (S K) (Formal.V → S K)) 1) at h
  rw [mul_one, map_add, map_mul, zero₁, zero_mul, add_zero, unitRead] at h
  exact h

/-- Tensor the empty-coefficient functional itself along P → R=P/(H_c). -/
def originalHcPVEmptyAfterBase22 {K : Type} [Field K] (c : K) :
    (Local.BaseRing c ⊗[S K] Ext (S K) (Formal.V → S K)) →ₗ[Local.BaseRing c]
      Local.BaseRing c :=
  (TensorProduct.AlgebraTensorModule.rid (S K) (Local.BaseRing c) (Local.BaseRing c)).toLinearMap.comp
    ((originalPVEmptyRead22 K).toLinearMap.baseChange (Local.BaseRing c))

/-- In the actual R-tensor, the same read on 1 ⊗ e_i gives the same quotient
coordinate. At i=t this is the ∅←{t} entry required by the fixed-cover test. -/
theorem originalHcPVEmptySingletonAfterBase22 {K : Type} [Field K] [CharZero K] (c : K)
    (i : Formal.V) :
    originalHcPVEmptyAfterBase22 c
      ((originalHcKoszulDifferential22 c).baseChange (Local.BaseRing c)
        ((1 : Local.BaseRing c) ⊗ₜ[S K]
          ExteriorAlgebra.ι (S K) (originalResidueUnitVector22 K i))) =
      Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X i) := by
  change originalPVEmptyRead22 K (originalHcKoszulDifferential22 c
    (ExteriorAlgebra.ι (S K) (originalResidueUnitVector22 K i))) • (1 : Local.BaseRing c) = _
  calc
    _ = (MvPowerSeries.X i : S K) • (1 : Local.BaseRing c) :=
      congrArg (fun r : S K => r • (1 : Local.BaseRing c)) (originalHcPVEmptySingleton22 c i)
    _ = algebraMap (S K) (Local.BaseRing c) (MvPowerSeries.X i) :=
      (Algebra.algebraMap_eq_smul_one _).symm
    _ = _ := rfl

end HigherReconstruction.D5Contact.Formal.Geometry.First
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVEmptySingleton22
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVEmptySingletonAfterBase22
