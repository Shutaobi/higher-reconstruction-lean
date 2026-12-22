import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! Actual original homogeneous coefficient and row of the three-input
Koszul transfer in the same suspended Sigma J frame. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

def koszulCubicLetters31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : Letters k (Sigma (J I)) :=
  koszulCoordinateLetters31 (n+1) (koszulTransferM331 A eu ev el er x y z)

theorem koszulCubicLetters_grade31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (l : J I r)
    (s : Sigma (J I))
    (hs : s ∈ (koszulCubicLetters31 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)).support) :
    susp (J I) s = degree (susp (J I)) [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]+1 := by
  have h : s.1 = n+1 := koszulCoordinateLetters_support31 _ _ s hs
  simp only [susp,h,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem koszulF3Row_grade31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (l : J I r) :
    Homogeneous false (degree (susp (J I)) [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]+1)
      (into b false n (koszulTransferF331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1))) := by
  have d : degree (susp (J I)) [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]+1 = n := by
    simp only [susp,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rw [d]
  exact into_grade b false n _

#print axioms koszulCubicLetters_grade31
#print axioms koszulF3Row_grade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
