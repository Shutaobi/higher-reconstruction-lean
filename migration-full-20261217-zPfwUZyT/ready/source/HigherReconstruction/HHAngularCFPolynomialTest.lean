import HigherReconstruction.HHAngularCFMatrixRead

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

open Ordinary Grid.Sym.Power

theorem sum_output {S : Type} {f : S → L P} {s : Finset S}
    (h : ∀ i ∈ s,Output P (f i)) : Output P (∑ i ∈ s,f i) := by
  intro z hz
  by_contra! hneg
  apply Finsupp.mem_support_iff.mp hz
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact Finsupp.notMem_support_iff.mp (fun t => hneg.not_ge (h i hi z t))

theorem closed_mean (g : ClosedTable R) : ClosedTable (Grid.Sym.average R) := by
  intro js hj w hw
  rw [← List.ofFn_get js,Grid.Sym.average_at,Pi.smul_apply,Finset.sum_apply]
  intro z hz
  apply sum_output _ z (Finsupp.support_smul hz)
  intro π _
  rw [Pi.smul_apply]
  intro t ht
  refine g _ ?_ w hw t (Finsupp.support_smul ht)
  intro i hi
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hi
  exact hj _ (List.get_mem js _)

theorem μ_closed (P : Palette k I) : Closed (Unsuspend.μ P) := by
  rw [← Unsuspend.multiplication]
  intro w h z hz
  exact mu P w h z (Finsupp.support_smul hz)

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
theorem component_closed (L : SlotOrders) : ClosedTable (matrixComponent A o P L) := by
  intro js hj
  rw [matrixComponent]
  split
  · exact μ_closed P
  rw [← evaluate_fixed,evaluate_word,List.ofFn_get]
  exact closed_mean (raw_closed o P A L) js hj

/-- Every evaluation occurring inside a target insertion remains
a polynomial evaluation before passing to the Laurent identity. -/
theorem insertion_ground (L : SlotOrders) (js : List (Key I)) (hj : Keys js)
    (w : List (E P)) (hw : Grounded w)
    (a : List (E P) × List (E P) × List (E P)) (ha : a ∈ Taylor.allCuts w)
    (z : E P) (hz : z ∈ (matrixComponent A o P L js a.2.1).support) :
    Grounded (a.1 ++ z :: a.2.2) := by
  rw [← Taylor.cuts_eq ha] at hw
  simp only [Grounded,List.forall_mem_append] at hw
  simp only [Grounded,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨hw.1,component_closed A o P L _ hj _ hw.2.1 z hz,hw.2.2⟩

#print axioms sum_output
#print axioms closed_mean
#print axioms μ_closed
#print axioms component_closed
#print axioms insertion_ground
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
