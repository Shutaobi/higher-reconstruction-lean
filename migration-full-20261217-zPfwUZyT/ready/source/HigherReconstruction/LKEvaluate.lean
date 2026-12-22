import HigherReconstruction.KUChain
import HigherReconstruction.DiagonalSelectedCellConvolution

/-! Binary evaluation in the suspended marker convention. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Rectifier
open BarTriangular BarVariation BarCoderivation HHBarMap
open scoped Classical
universe u v
variable {k : Type u} [Field k] {I : Type v}
set_option maxHeartbeats 410000

theorem eval_pair (m : Ops k I) (x y : Letters k I) :
    evaluate m [] [x,y] = pair m x y := by
  have h : Finsupp.linearCombination k (fun a => evaluate m [a] [y]) =
      (pair m).flip y := by
    apply Finsupp.lhom_ext
    intro a r
    have h' : Finsupp.linearCombination k (fun b => m [a,b]) =
        pair m (Finsupp.single a 1) := by
      apply Finsupp.lhom_ext
      intro b s
      rw [show Finsupp.single b s = s • Finsupp.single b (1:k) by simp,
        map_smul,map_smul,Finsupp.linearCombination_single,one_smul,pair_single]
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,
      map_smul,map_smul,Finsupp.linearCombination_single,one_smul,LinearMap.flip_apply]
    exact congrArg (fun l : Letters k I →ₗ[k] Letters k I => r • l y) h'
  exact LinearMap.congr_fun h x

#print axioms eval_pair
end HigherReconstruction.ContactDescent.Small.SelectedCells.Rectifier
end
