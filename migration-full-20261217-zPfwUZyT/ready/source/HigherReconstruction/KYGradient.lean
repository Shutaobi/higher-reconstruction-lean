import HigherReconstruction.KYOriginal
import HigherReconstruction.KYDiff

/-!
# The actual differential on reverse letters is the completed cyclic gradient
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

open Weights
variable {W : Series k J} (G : Gamma (bouquet J) W)

theorem diff_rev (a : J) :
    differential G (rev k a) = incl k J (D a (potential G.normal) 1) := by
  apply (unpack k J).injective
  rw [unpack_diff,rev,unpack_letter]
  have h : G.gr.d (delta k [reverse a]) ∈ G.gr.C 0 := G.gr.shift (star_grade G a)
  apply series_inj G h ((degree_mem G _ _).mp (incl_degree G _))
  rw [series_incl,D_cyclic,gradient_eq]
  rfl

theorem D_cyeq {x y : Free k J} (h : CyEq x y) (a : J) :
    D a x 1 = D a y 1 := by
  have hu : ∀ i, 0 < order J i := fun _ => Nat.zero_lt_one
  have hp := (asFormal x).property
  have hq := (asFormal y).property
  have he := (cyclic_iff hu hp hq).mp ((cyclic_iff_all hu hp hq).mpr h)
  apply Subtype.ext
  change (asFormal (D a x 1)).val = (asFormal (D a y 1)).val
  rw [D_cyclic,D_cyclic,dCyc_congr hu hp hq he]

#print axioms diff_rev
#print axioms D_cyeq
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
