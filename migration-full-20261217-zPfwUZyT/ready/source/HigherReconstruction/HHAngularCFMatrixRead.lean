import HigherReconstruction.HHAngularCFMatrixSupport

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross
namespace Matrix
open Grid.CFSource

namespace Polynomial
open Weight.CellLink (joint joint_total joint_total_support joint_width joint_width_support)
variable {p t q r : ℤ} {v u : Exterior k I}

open Ordinary
variable (o : Weight.Labels I) (P : Palette k I)

/-- Exactly the polynomial homogeneous component in *any* chosen
palette, with no compatibility of its generators with ordered blades
assumed in advance. -/
theorem output_iff :
    v ∈ basePart o k p ↔ v ∈ piece k I p ∧ Output P (P.basic.repr v) := by
  constructor
  · intro h
    refine Submodule.span_induction
      (p:=fun y _ => y ∈ piece k I p ∧ Output P (P.basic.repr y)) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨a,ha,rfl,rfl⟩
      exact ⟨(base_hom o a).int,fun z hz =>
        (homogeneous P (base_hom o a) (d:=a.1) (by dsimp; omega) z hz).symm ▸ ha⟩
    · simp [Output]
    · intro x y _ _ hx hy
      refine ⟨Submodule.add_mem _ hx.1 hy.1,?_⟩
      rw [map_add]
      intro z hz
      exact (Finset.mem_union.mp (Finsupp.support_add hz)).elim (hx.2 z) (hy.2 z)
    · intro c x _ hx
      refine ⟨Submodule.smul_mem _ _ hx.1,?_⟩
      rw [map_smul]
      exact fun z hz => hx.2 z (Finsupp.support_smul hz)
  rintro ⟨hv,ho⟩
  rw [← P.basic.linearCombination_repr v,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro z hz
  apply Submodule.smul_mem
  rw [← P.evenFrame.support hv z hz]
  exact base_mem o (Hom.basic P z) (by change 0 ≤ Taylor.internal P false z - Taylor.exterior P z; rw [gap]; exact mul_nonneg (by decide) (ho z hz))

variable [LinearOrder K] (A : Star.Analytic K k)
theorem raw_closed (L : SlotOrders) : ClosedTable (matrixRows A o P L) := by
  intro js hj w hw
  cases js with
  | nil => exact fun _ hz => by simp [matrixRows] at hz
  | cons a l =>
    let j : Fin (l.length+1) → Key I := (a::l).get
    refine ((output_iff o P (p:=result P j w.get)).mp ?_).2
    apply Submodule.sum_mem
    intro s _
    exact graph9_polynomial o P A j w.get
      (fun i => hj _ (List.get_mem (a::l) i)) (fun i => hw _ (List.get_mem w i)) _

#print axioms output_iff
#print axioms raw_closed
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
