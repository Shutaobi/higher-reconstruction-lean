import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisThroughThreeCut31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisCubicVacuumRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBinaryBasisVacuumLeftLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBinaryBasisVacuumRightLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31
import HigherReconstruction.BarNormalizedDefect
import HigherReconstruction.HHBarLiftUnit
import HigherReconstruction.KGDiff

/-! The original through-three stage is strictly unital. Its binary
operations and Taylor rows and all three sides of the original cubic
normalization are consumed, rather than assumed at the final stage. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))
local notation "g" => (susp (J I))
local notation "m" => (originalShortBasisOpsThroughThree31 A)
local notation "F" => (originalShortBasisWordMapThroughThree31 A)

private theorem originalShortBinaryBasisF2_zeroFrame31 {p q n : ℤ}
    (e : p+q=n+1) (i : J I p) (j : J I q)
    (h : koszulTransferF231 A e (Pi.single i 1) (Pi.single j 1) = 0) :
    originalShortF2BasisCochain31 A (Sigma.mk p i) (Sigma.mk q j) = 0 := by
  have hn : n=p+q-1 := by omega
  subst n
  exact h

private theorem originalShortBinaryBasisF2_vacuum31 (x y : Sigma (J I)) (h : vac ∈ [x,y]) :
    originalShortF2BasisCochain31 A x y = 0 := by
  rcases List.mem_cons.mp h with hx | hy
  · subst x
    rcases y with ⟨q,j⟩
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, q=n+1 := ⟨q-1,by omega⟩
    exact originalShortBinaryBasisF2_zeroFrame31 A (zero_add (n+1)) (vacuumColumn I) j
      (koszulTransferF2_leftUnit31 A n (Pi.single j 1))
  · have eq : vac = y := by simpa using hy
    subst y
    rcases x with ⟨p,i⟩
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, p=n+1 := ⟨p-1,by omega⟩
    exact originalShortBinaryBasisF2_zeroFrame31 A (add_zero (n+1)) i (vacuumColumn I)
      (koszulTransferF2_rightUnit31 A n (Pi.single i 1))

theorem originalShortBasisOpsThroughThree_unitOps31 :
    BarNormalizedDefect.UnitOps g vac m := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro x
    rw [originalShortBasisOpsThroughThree_before31 A [x] (by simp)]
    rfl
  · intro x
    rw [originalShortBasisOpsThroughThree_before31 A [vac,x] (by simp)]
    exact originalShortM2Basis_vacuumLeft31 A x
  · intro x
    rw [originalShortBasisOpsThroughThree_before31 A [x,vac] (by simp)]
    exact originalShortM2Basis_vacuumRight31 A x
  · intro w h long
    match w with
    | [] => simp at long
    | [_] => simp at long
    | [_,_] => simp at long
    | [x,y,z] =>
      rw [originalShortBasisOpsThroughThree_before31 A [x,y,z] (by simp)]
      exact (originalShortCubicBasisRows_vacuum31 A x y z h).2
    | x :: y :: z :: q :: rest =>
      apply originalShortBasisOpsThroughThree_after31
      change 4 ≤ rest.length + 1 + 1 + 1 + 1
      omega

theorem originalShortBasisWordMapThroughThree_unital31 :
    DGSide.Lift.Unital vac F := by
  constructor
  · rw [originalShortBasisWordMapThroughThree_read31]
    rfl
  · rw [originalShortBasisWordMapThroughThree_read31]
    change Assemble.put Z 0 (A.s 0 (Pi.single (vacuumColumn I) 1)) = (1 : (X).T)
    calc
      _ = Assemble.put Z 0 (Z).u := congrArg (fun x => Assemble.put Z 0 x) A.unit
      _ = _ := rfl
  · intro w h long
    match w with
    | [] => simp at long
    | [_] => simp at long
    | [x,y] =>
      rw [originalShortBasisWordMapThroughThree_before31 A [x,y] (by simp),
        originalShortBasisWordMap_read31]
      change Assemble.put Z (x.1+y.1-1) (originalShortF2BasisCochain31 A x y) = 0
      rw [originalShortBinaryBasisF2_vacuum31 A x y h,map_zero]
    | [x,y,z] =>
      rw [originalShortBasisWordMapThroughThree_before31 A [x,y,z] (by simp),
        originalShortBasisWordMap_read31]
      change Assemble.put Z (x.1+y.1+z.1-2) (originalShortF3BasisCochain31 A x y z) = 0
      rw [(originalShortCubicBasisRows_vacuum31 A x y z h).1,map_zero]
    | x :: y :: z :: q :: rest =>
      apply originalShortBasisWordMapThroughThree_after31
      change 4 ≤ rest.length + 1 + 1 + 1 + 1
      omega

#print axioms originalShortBasisOpsThroughThree_unitOps31
#print axioms originalShortBasisWordMapThroughThree_unital31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
