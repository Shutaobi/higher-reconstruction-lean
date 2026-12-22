import HigherReconstruction.D5GeoKernelFold
/-! The two identifications H⁻¹→B and H⁻¹→H¹ commute with folding.
In particular the actual representative of the *inverse* periodicity
class sends this H¹ comparison back to the Booth map on the nose. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600

attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {R : Type u} [Ring R] [Algebra k R]
    {L : AlgebraDG k} (b : Booth (full W) L)
    (p : Period L) (m : Mark L R) (e : W.words.fragment.H0 ≃ₐ[k] R)
    (u : ∀ x, e (fullH0 W x) = m.label (b.xi.onH 0 x))
    (s : (balanced W).Choice)


def raised : LinearMap.ker (balanced W).bd ≃ₗ[k] H L 1 :=
  (negative W).trans (Along.shifted b p m)

theorem raised_apply (x : LinearMap.ker (balanced W).bd) :
    raised W b p m x = multiply (cls L 2 p.x) (b.xi.onH (-1) (negative W x)) rfl :=
  Along.shifted_apply b p m _

theorem raised_project (x : LinearMap.ker (balanced W).bd) :
    p.project 1 (raised W b p m x) = folded W b p m x :=
  (p.project 1).apply_symm_apply _

theorem raised_left (x : LinearMap.ker (balanced W).bd) :
    multiply (cls L (-2) p.y) (raised W b p m x) rfl = b.xi.onH (-1) (negative W x) := by
  apply p.π_injective
  rw [Along.project_mul,show p.π (-2) (cls L (-2) p.y) = 1 from p.fold_inverse,one_mul]
  exact congrArg Subtype.val (raised_project W b p m x)

theorem raised_right (x : LinearMap.ker (balanced W).bd) :
    multiply (raised W b p m x) (cls L (-2) p.y) rfl = b.xi.onH (-1) (negative W x) := by
  apply p.π_injective
  rw [Along.project_mul,show p.π (-2) (cls L (-2) p.y) = 1 from p.fold_inverse,mul_one]
  exact congrArg Subtype.val (raised_project W b p m x)

theorem raised_cycle (z : W.words.fragment.Z) :
    multiply (cls L (-2) p.y)
      (raised W b p m (W.words.fragment.projectCycles z)) rfl =
      b.xi.onH (-1) (cls (full W) (-1) (word W z)) := by
  rw [raised_left,negative_mk]

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
