import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticComplete31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The actual F₄ and M₄ basis rows are the two prescribed projections
of the already-closed native quartic obstruction, with the same
four slots and degree frame. This does not assume a full transfer. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

abbrev originalShortQuarticBasisDegree31 (a d e f : Sigma (J I)) : ℤ :=
  a.1+d.1+e.1+f.1-3

def originalShortQuarticBasisFrame31 (a d e f : Sigma (J I)) :
    KoszulQuarticDegreeFrame31 a.1 d.1 e.1 f.1 (originalShortQuarticBasisDegree31 a d e f) :=
  koszulQuarticDegreeFrameOfTotal31 (by
    dsimp only [originalShortQuarticBasisDegree31]
    omega)

def originalShortQuarticBasisTerms31 (a d e f : Sigma (J I)) :
    KoszulQuarticWordTerms31 b (originalShortQuarticBasisDegree31 a d e f) :=
  actualKoszulQuarticWordTerms31 A (originalShortQuarticBasisFrame31 a d e f)
    (Pi.single a.2 1) (Pi.single d.2 1) (Pi.single e.2 1) (Pi.single f.2 1)

def originalShortF4BasisCochain31 (a d e f : Sigma (J I)) :
    (SideData.KoszulC b).X (originalShortQuarticBasisDegree31 a d e f) :=
  -(A.t _ (originalShortQuarticBasisTerms31 A a d e f).defect)

def originalShortM4BasisCoefficients31 (a d e f : Sigma (J I)) :
    J I (originalShortQuarticBasisDegree31 a d e f+1) → k :=
  A.p _ (originalShortQuarticBasisTerms31 A a d e f).defect

def originalShortM4BasisRow31 (a d e f : Sigma (J I)) : Letters k (Sigma (J I)) :=
  koszulCoordinateLetters31 _ (originalShortM4BasisCoefficients31 A a d e f)

theorem originalShortQuarticBasis_balance31 (a d e f : Sigma (J I)) :
    let n := originalShortQuarticBasisDegree31 a d e f
    let T := originalShortQuarticBasisTerms31 A a d e f
    (SideData.KoszulC b).d (n+1) T.defect = 0 ∧ T.stasheff = 0 ∧
      (SideData.KoszulC b).d n (originalShortF4BasisCochain31 A a d e f) + T.defect =
        A.s (n+1) (originalShortM4BasisCoefficients31 A a d e f) :=
  actualKoszulQuarticWord_complete31 A (originalShortQuarticBasisFrame31 a d e f)
    (Pi.single a.2 1) (Pi.single d.2 1) (Pi.single e.2 1) (Pi.single f.2 1)

theorem originalShortM4Basis_grade31 (a d e f z : Sigma (J I))
    (h : z ∈ (originalShortM4BasisRow31 A a d e f).support) :
    susp (J I) z = degree (susp (J I)) [a,d,e,f]+1 := by
  have hz : z.1 = originalShortQuarticBasisDegree31 a d e f+1 :=
    koszulCoordinateLetters_support31 _ _ z h
  simp only [susp,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  dsimp only [originalShortQuarticBasisDegree31] at hz
  omega

#print axioms originalShortQuarticBasis_balance31
#print axioms originalShortM4Basis_grade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
