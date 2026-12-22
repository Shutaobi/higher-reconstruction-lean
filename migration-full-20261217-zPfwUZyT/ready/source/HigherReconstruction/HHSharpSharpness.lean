import HigherReconstruction.HHSharpFailure
import HigherReconstruction.HHSharpIntrinsic
import HigherReconstruction.HHSharpComplete

/-!
# The actual nonextendable section maps in both examples of §4.

Here the degree parameter of Grading.Failure is one less than d in the
second test: its input is the shallower P_{d−3}, not P_{d−2}.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace TensorWords
variable (k) (d : ℤ)

set_option maxHeartbeats 800000 in
theorem no_matrix (h : 2 ≤ d) :
    (empty k).Failure (single k d h) AlgEquiv.refl d h := by
  obtain ⟨u,v,_,_,_,_,z,nz,_⟩ := matrix_example k d h
  exact Grading.failure (empty k) (single k d h) _ d h
    (zeroPart k PEmpty nilDegree nilNeg) (zeroPart k PUnit _ (oneNeg d h)) u v (1-d) z nz

set_option maxHeartbeats 800000 in
theorem no_depth (h : 3 ≤ d) :
    (single k d (geTwo h)).Failure (pair k d h) AlgEquiv.refl (d-1) (by omega) := by
  obtain ⟨u,v,_,_,_,_,z,nz,_⟩ := depth_example k d h
  refine Grading.failure (single k d (geTwo h)) (pair k d h) _ (d-1) (by omega)
    (zeroPart k PUnit _ (oneNeg d (geTwo h))) (zeroPart k _ _ (twoNeg d h)) ?_ ?_ (2-d) z nz
  · rw [show 2-(d-1)=3-d by omega];exact u
  · rw [show 2-(d-1)=3-d by omega];exact v

end TensorWords

namespace Laurent
variable (k) (d : ℤ) (hd : 2 ≤ d)

theorem plain_z : (plain k).ZeroPart := ⟨fun x => ⟨x,rfl⟩,fun _ _ e => e⟩

set_option maxHeartbeats 800000 in
theorem no_finite :
    (plain k).Failure (graded k d hd) AlgEquiv.refl d hd := by
  exact Grading.failure (plain k) (graded k d hd) _ d hd (plain_z k) (zeroPart k d hd)
    (plain_cut k _ (by omega)) (cut k d hd) (1-d) (plain_other k _ (by omega))
    (layer_nonzero k d hd)

end Laurent

end HigherReconstruction.HHSharp
