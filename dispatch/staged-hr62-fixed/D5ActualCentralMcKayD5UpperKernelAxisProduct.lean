import D5ActualCentralMcKayD5OriginalUpperCoeffKernel

/-! Expand the actual substitution-kernel product on the three original
lower axes. Zero exponents are filled by the corresponding unit
factors, with no assumption that the support contains all axes. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def originalD5McKayUpperKernelProduct (i : K) (d : Chart.Axis →₀ ℕ) : D5McKayUpperRing K :=
  d.prod (fun j n => originalD5McKayUpperVar K i j ^ n)

theorem originalD5McKayUpperCoeffKernel_eq_product_coeff (i : K) (e : Bool →₀ ℕ)
    (d : Chart.Axis →₀ ℕ) :
    originalD5McKayUpperCoeffKernel K i e d =
      MvPowerSeries.coeff (R := K) e (originalD5McKayUpperKernelProduct K i d) := rfl

theorem originalD5McKayUpperKernelProduct_axes (i : K) (d : Chart.Axis →₀ ℕ) :
    originalD5McKayUpperKernelProduct K i d =
      originalD5McKayUpperVar K i Chart.Axis.x ^ d Chart.Axis.x *
      originalD5McKayUpperVar K i Chart.Axis.u ^ d Chart.Axis.u *
      originalD5McKayUpperVar K i Chart.Axis.z ^ d Chart.Axis.z := by
  classical
  let t : Finset Chart.Axis := {Chart.Axis.x, Chart.Axis.u, Chart.Axis.z}
  have h : d.support ⊆ t := by
    intro a _
    cases a <;> simp [t]
  calc
    _ = ∏ j ∈ t, originalD5McKayUpperVar K i j ^ d j :=
      Finsupp.prod_of_support_subset d h (fun j n => originalD5McKayUpperVar K i j ^ n)
        (fun j _ => pow_zero (originalD5McKayUpperVar K i j))
    _ = _ := by simp [t, mul_assoc]

#print axioms originalD5McKayUpperCoeffKernel_eq_product_coeff
#print axioms originalD5McKayUpperKernelProduct_axes
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
