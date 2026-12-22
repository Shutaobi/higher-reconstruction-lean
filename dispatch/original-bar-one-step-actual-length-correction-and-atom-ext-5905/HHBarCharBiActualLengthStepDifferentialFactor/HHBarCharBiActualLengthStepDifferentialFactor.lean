import HigherReconstruction.HHBarCharBiActualTopEnvelopeModule

/-! On the actual bounded bar step the differential factors through
the top length after killing the previous bound. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

def actualGradedLengthStepD (n : ℕ) (q : ℤ) :
    ↥(algebraicBarLength D n q) →ₗ[k] ↥(algebraicBarLength D n (q+1)) :=
  LinearMap.codRestrict (algebraicBarLength D n (q+1))
    (((bar D).d q).comp (algebraicBarLength D n q).subtype)
    (fun z => algebraicBarLength_d D n z.property)

def actualTopLengthStepIncl (n : ℕ) (q : ℤ) :
    (actualTopLengthComplex D n).X q →ₗ[k] ↥(algebraicBarLength D n q) :=
  LinearMap.codRestrict (algebraicBarLength D n q) (actualTopLengthIncl D n q)
    (fun z => supported_imp (P:=fun w : List A => w.length=n+2) z.property.1
      (fun _ h => le_of_eq h))

def actualLengthStepTopRead (n : ℕ) (q : ℤ) :
    ↥(algebraicBarLength D n q) →ₗ[k] (actualTopLengthComplex D n).X q :=
  (actualTopLengthRead D n q).comp (algebraicBarLength D n q).subtype

theorem actualLengthStepTopRead_incl (n : ℕ) (q : ℤ)
    (z : (actualTopLengthComplex D n).X q) :
    actualLengthStepTopRead D n q (actualTopLengthStepIncl D n q z) = z :=
  actualTopLengthRead_incl D n q z

theorem actualLengthStepTopRead_d (n : ℕ) (q : ℤ) (z : algebraicBarLength D n q) :
    actualLengthStepTopRead D n (q+1) (actualGradedLengthStepD D n q z) =
      (actualTopLengthComplex D n).d q (actualLengthStepTopRead D n q z) := by
  apply Subtype.ext
  have hz : z.val.val ∈ upperWords k A (n+2) := z.property
  exact (actualTopLengthD_read D (n:=n) hz).symm

theorem actualLengthStep_remainder_previous (n : ℕ) (q : ℤ) (z : algebraicBarLength D n q) :
    (z - actualTopLengthStepIncl D n q (actualLengthStepTopRead D n q z)).val.val ∈
      upperWords k A (n+1) := by
  have hz : z.val.val ∈ upperWords k A (n+2) := z.property
  exact lengthPick_remainder (n:=n) hz

theorem actualTopLengthStep_d_defect_previous (n : ℕ) (q : ℤ)
    (z : (actualTopLengthComplex D n).X q) :
    (actualGradedLengthStepD D n q (actualTopLengthStepIncl D n q z) -
      actualTopLengthStepIncl D n (q+1) ((actualTopLengthComplex D n).d q z)).val.val ∈
      upperWords k A (n+1) := by
  have h := actualLengthStep_remainder_previous D n (q+1)
    (actualGradedLengthStepD D n q (actualTopLengthStepIncl D n q z))
  rw [actualLengthStepTopRead_d,actualLengthStepTopRead_incl] at h
  exact h

variable {T : Type*} [AddCommGroup T] [Module k T]

theorem actualLengthStepResidual_factor (n : ℕ) (q : ℤ)
    (R : ↥(algebraicBarLength D n q) →ₗ[k] T)
    (kills : ∀ x : algebraicBarLength D n q, x.val.val ∈ upperWords k A (n+1) → R x=0)
    (z : algebraicBarLength D n q) :
    R z = R (actualTopLengthStepIncl D n q (actualLengthStepTopRead D n q z)) :=
  sub_eq_zero.mp ((map_sub R _ _).symm.trans
    (kills _ (actualLengthStep_remainder_previous D n q z)))

theorem actualLengthStepResidual_topDifferential (n : ℕ) (q : ℤ)
    (R : ↥(algebraicBarLength D n (q+1)) →ₗ[k] T)
    (kills : ∀ x : algebraicBarLength D n (q+1), x.val.val ∈ upperWords k A (n+1) → R x=0)
    (z : (actualTopLengthComplex D n).X q) :
    R (actualGradedLengthStepD D n q (actualTopLengthStepIncl D n q z)) =
      R (actualTopLengthStepIncl D n (q+1) ((actualTopLengthComplex D n).d q z)) :=
  sub_eq_zero.mp ((map_sub R _ _).symm.trans
    (kills _ (actualTopLengthStep_d_defect_previous D n q z)))

#print axioms actualLengthStepTopRead_d
#print axioms actualTopLengthStep_d_defect_previous
#print axioms actualLengthStepResidual_factor
#print axioms actualLengthStepResidual_topDifferential
end HigherReconstruction.Characteristic.DiagonalBar
