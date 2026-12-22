import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31

/-! Exact Flat reads of the same single native short-word map.
There is no second choice of Tate or unital basis. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

theorem originalShortBasisFlat_nil31 : G [] = 0 := map_zero _

theorem originalShortBasisFlat_unary31 (n : ℤ) (a : J I n) :
    G [⟨n,a⟩] = into b false n (A.s n (Pi.single a 1)) :=
  Native.read_put (b:=b) _ _

theorem originalShortBasisFlat_binary31 {p q n : ℤ} (e : p+q=n+1)
    (i : J I p) (j : J I q) :
    G [⟨p,i⟩,⟨q,j⟩] =
      into b false n (koszulTransferF231 A e (Pi.single i 1) (Pi.single j 1)) := by
  calc
    _ = originalShortF2BasisRow31 A ⟨p,i⟩ ⟨q,j⟩ := Native.read_put (b:=b) _ _
    _ = _ := originalShortF2Basis_read31 A e i j

theorem originalShortBasisFlat_ternary31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (l : J I r) :
    G [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩] =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)) := by
  calc
    _ = originalShortF3BasisRow31 A ⟨p,i⟩ ⟨q,j⟩ ⟨r,l⟩ := Native.read_put (b:=b) _ _
    _ = _ := originalShortF3Basis_read31 A eu ev el er i j l

theorem originalShortBasisFlat_quartic31 (a d e f : Sigma (J I)) :
    G [a,d,e,f] = into b false (originalShortQuarticBasisDegree31 a d e f)
      (originalShortF4BasisCochain31 A a d e f) :=
  Native.read_put (b:=b) _ _

#print axioms originalShortBasisFlat_unary31
#print axioms originalShortBasisFlat_binary31
#print axioms originalShortBasisFlat_ternary31
#print axioms originalShortBasisFlat_quartic31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
