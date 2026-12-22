import HigherReconstruction.D5GeoPeriodMark
import HigherReconstruction.PeifferFull
/-! Canonical multiplicative H⁰ label on the actual signed h-adjoined
quotient, computed by augmentation on cycles. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
open PeifferBar PeifferBar.Adjoined
universe u
variable {K : Type u} [Field K] {Λ R : Type u}
  [Ring Λ] [Algebra K Λ] [Ring R] [Algebra K R]
  (W : HAdjoin.Data K Λ) (α : W.words.fragment.H0 ≃ₐ[K] R)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 9000

def adjoined : Mark (full W) R where
  label := (fullH0 W).trans α.toLinearEquiv
  one := by
    change α (fullH0 W _) = _
    rw [cls,fullH0_mk]
    change α (aug W 1) = _
    rw [map_one,map_one]
  mul := by
    intro x y
    change α (fullH0 W _) = α (fullH0 W _) * α (fullH0 W _)
    simp only [cls,fullH0_mk]
    change α (aug W (x.val * y.val)) = _
    rw [map_mul,map_mul]

theorem adjoined_cycle (x : Cy (full W) 0) :
    (adjoined W α).label (cls (full W) 0 x) = α (aug W x.val) :=
  congrArg α (fullH0_mk W x)

theorem connective : (full W).Connective :=
  (full W).connective_of_nonpositive (full_nonpositive W)

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
