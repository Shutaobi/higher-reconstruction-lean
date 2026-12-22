import HigherReconstruction.KZOriginal
import HigherReconstruction.HHBCFullEndpoint

/-! The unlifted Σ J schema and both actual maps of the full, non-residual
Koszul contraction, in the universe used by the selected COS comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open PointRecovery.Morita HHPrimitive HHPrimitive.Anchor
open scoped Classical
universe v
set_option maxHeartbeats 340000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5200
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}
  (D : ChosenContraction b F)
  (t : Taylor b false (susp J) m F) (hm : ContactDescent.Small.Minimal (susp J) m)

local notation "Z" => Assemble.dg (HExt.model b false)

def homogeneousMark (n : ℤ) :
    (J n →₀ k) ≃ₗ[k] COS.H Z n :=
  (Finsupp.linearEquivFunOnFinite k k (J n)).trans
    ((D.endpoint t hm n).trans (Assemble.grade (HExt.model b false) n))

def outerMark : Letters k (Sigma J) ≃ₗ[k] (Π₀ n, COS.H Z n) :=
  (sigmaFinsuppLequivDFinsupp k).trans
    (DFinsupp.mapRange.linearEquiv (D.homogeneousMark t hm))

theorem outer_at (x : Letters k (Sigma J)) (n : ℤ) :
    D.outerMark t hm x n = D.homogeneousMark t hm n
      (sigmaFinsuppLequivDFinsupp k x n) := rfl

omit [∀ n, Fintype (J n)] in
theorem pure_grade (n : ℤ) (j : J n) :
    sigmaFinsuppLequivDFinsupp k (Finsupp.single (⟨n,j⟩ : Sigma J) (1:k)) =
      DFinsupp.single n (Finsupp.single j 1) := by
  apply DFinsupp.ext
  intro r
  apply Finsupp.ext
  intro a
  change Finsupp.single (⟨n,j⟩ : Sigma J) (1:k) ⟨r,a⟩ = _
  by_cases h : r = n
  · subst r
    rw [DFinsupp.single_eq_same,Finsupp.single_apply,Finsupp.single_apply]
    simp
  · have e : (⟨n,j⟩ : Sigma J) ≠ ⟨r,a⟩ := fun q => h (congrArg Sigma.fst q).symm
    rw [Finsupp.single_apply,if_neg e,DFinsupp.single_eq_of_ne h,Finsupp.zero_apply]

theorem outer_single (n : ℤ) (j : J n) :
    D.outerMark t hm (Finsupp.single (⟨n,j⟩ : Sigma J) 1) =
      DFinsupp.single n (Assemble.grade (HExt.model b false) n
        (cls (KoszulC b) n (D.sec n (Pi.single j 1)))) := by
  rw [outerMark,LinearEquiv.trans_apply,pure_grade,
    ShiftRows.grade_single (D.homogeneousMark t hm)]
  congr 1
  rw [homogeneousMark,LinearEquiv.trans_apply,Finsupp.linearEquivFunOnFinite_single,
    LinearEquiv.trans_apply,D.endpoint_forward]

#print axioms homogeneousMark
#print axioms outerMark
#print axioms outer_at
#print axioms pure_grade
#print axioms outer_single

end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end
