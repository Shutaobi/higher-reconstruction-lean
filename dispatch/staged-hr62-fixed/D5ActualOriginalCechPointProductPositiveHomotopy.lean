import D5ActualOriginalCechPointProductHomotopyAt

/-! Positive horizontal degrees of the actual point-product
coefficient are contracted on the literal original Fin 6 cover.
This concerns neither the cohomology of its source End(T₀) nor a
derived global comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K))

local notation "CRead" => nativeD5OriginalCechPointProductRead K I
local notation "CD" => nativeD5OriginalCechPointProductDifferential K I
local notation "CH" => nativeD5OriginalCechPointProductH K I

theorem nativeD5OriginalCechPointProductH_zero (n : ℕ) :
    CH n (0 : NativeD5OriginalCechPointProductSlots K I (n+1)) = 0 := rfl

theorem nativeD5OriginalCechPointProduct_positive_homotopy (n : ℕ)
    (c : NativeD5OriginalCechPointProductSlots K I (n+1)) :
    CD n (CH n c) + CH (n+1) (CD (n+1) c) = c := by
  funext t p
  let y := CRead (CD n (CH n c)) t p.property
  let z := CRead c t p.property
  change y + CRead (CH (n+1) (CD (n+1) c)) t p.property = z
  rw [nativeD5OriginalCechPointProductHomotopy_at]
  calc
    y + (z-y) = (y+z)-y := (add_sub_assoc y z y).symm
    _ = (z+y)-y := congrArg (fun b : I p.val => b-y) (add_comm y z)
    _ = z := add_sub_cancel_right z y

theorem nativeD5OriginalCechPointProduct_positive_boundary (n : ℕ)
    (c : NativeD5OriginalCechPointProductSlots K I (n+1)) (hc : CD (n+1) c = 0) :
    CD n (CH n c) = c := by
  have h := nativeD5OriginalCechPointProduct_positive_homotopy K I n c
  rwa [hc, nativeD5OriginalCechPointProductH_zero, add_zero] at h

#print axioms nativeD5OriginalCechPointProductH_zero
#print axioms nativeD5OriginalCechPointProduct_positive_homotopy
#print axioms nativeD5OriginalCechPointProduct_positive_boundary
end HigherReconstruction.D5ActualAffine
end
