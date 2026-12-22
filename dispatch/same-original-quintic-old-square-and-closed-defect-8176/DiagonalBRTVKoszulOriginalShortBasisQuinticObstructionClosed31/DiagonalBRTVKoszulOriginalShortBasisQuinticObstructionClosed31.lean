import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferSquareBelow31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectFilFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticDefectCochain31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSquarePrimitiveSectionRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1FixedGradeInjective31
import HigherReconstruction.DiagonalBRTVKoszulOriginalSameGradeObstructionProjection31

/-! The old quintic obstruction is closed on the original five-letter
word. The first-length Bianchi law and the strictly shorter induction
produce a primitive, whose single native grade is seen by the actual
unary section. Neither current curvature vanishing nor current source
square vanishing is supplied as an input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap HigherReconstruction.HHPrimitive.COS.Back
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
local notation "B" => (insertionBar g m)
local notation "U" => (LinearMap.comp B B)
local notation "E" => (originalPlusTransferDefect31 X g m F)
variable (a d e f y : Sigma (J I))
local notation "w" => ([a,d,e,f,y] : List (Sigma (J I)))
local notation "n" => (degree g w+1)
local notation "o" => (originalShortBasisQuinticObstructionCochain31 A a d e f y)

theorem originalShortBasisQuintic_obstructionClosed_squareZero31 :
    (Z).c.d (n+1) o = 0 ∧ U (word w) = 0 := by
  let ξ : Letters k (Sigma (J I)) := corestrict (U (word w))
  let v : J I ((n+1)+1) → k := fun c => ξ ⟨(n+1)+1,c⟩
  have short : Fil (List.length w) E := originalShortBasisDefect_filFive31 A
  have hPar : Parity g g 1 m := originalShortBasisOps_parity31 A
  have hF : Weight X g 1 F := originalShortBasisWordMap_weight31 A
  have hu : ∀ c : Sigma (J I), m [c] = 0 := fun _ => rfl
  have h₀ : F (word []) = 0 := originalShortBasisWordMap_read31 A []
  have hB : ∀ z : List (Sigma (J I)),
      B (word z) ∈ BarTriangular.Homogeneous k g (degree g z+1) :=
    originalPlusInsertion_grade_withoutSquare31 g m (originalShortBasisOps_integerGrade31 A)
  have kill (j : ℤ) (z : Letters k (Sigma (J I))) (hz : ∀ c ∈ z.support, g c = j)
      (image : F (BarTriangular.letter z) = 0) : z = 0 := by
    refine originalShortBasisF1_letter_injectiveFixedSuspension31 A j (x:=z) (y:=0) hz ?_ ?_
    · intro c hc
      simp at hc
    · simpa only [map_zero] using image
  have primitive : U (word w) = BarTriangular.letter ξ :=
    originalPlusTransfer_firstUnprocessed_squareLetter31 X g m F
      hPar hF hu h₀ hB kill (by simp) short
  have sectionRead : F (BarTriangular.letter ξ) = Assemble.put Z ((n+1)+1) (A.s ((n+1)+1) v) :=
    originalShortBasis_squareCorestrict_sectionRead31 A w
  have raw : (X).d (E (word w)) = -F (U (word w)) :=
    originalPlusTransfer_firstLength31 X g m F hPar hF hu h₀ w short
  have read : E (word w) = Assemble.put Z (n+1) o :=
    originalShortBasisQuinticObstructionCochain_read31 A a d e f y
  have curve : Assemble.d Z (Assemble.put Z (n+1) o) =
      -(Assemble.put Z ((n+1)+1) (A.s ((n+1)+1) v)) := by
    rw [read,primitive,sectionRead] at raw
    exact raw
  obtain ⟨closed,vZero⟩ := originalKoszulObstruction_projectCurvature31 A (n+1) o v curve
  have imageZero : F (BarTriangular.letter ξ) = 0 := by
    simp only [sectionRead,vZero,map_zero]
  have sameGrade : ∀ c ∈ ξ.support, g c = n+1 := by
    intro c hc
    have h : g c = degree g w+2 := originalWordSquare_corestrictGrade31 g B hB w c hc
    exact h.trans (by omega)
  have ξZero : ξ = 0 := kill (n+1) ξ sameGrade imageZero
  exact ⟨closed,by rw [primitive,ξZero,map_zero]⟩

#print axioms originalShortBasisQuintic_obstructionClosed_squareZero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
