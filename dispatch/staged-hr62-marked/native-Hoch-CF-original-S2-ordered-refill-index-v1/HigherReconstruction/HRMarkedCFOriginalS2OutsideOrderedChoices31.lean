import HigherReconstruction.HRMarkedCFOriginalS2OutsideMarkedSlots31
import HigherReconstruction.HRMarkedCFOriginalS2ClusterIndex31

/-! The complete original Leibniz refilling index is exactly a function
from the original quotient graph's ordered incoming slots at the marked
ground to the actual cluster. Nonmarked targets retain their unique
original lift. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1200000

def cfOriginalS2MarkedFibre_equiv31 (i : CFOriginalS2OutsideMarkedAxis31 F L h) :
    CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i.val).2 ≃
      Fin (F.aerials.card+F.grounds.card) :=
  (Equiv.cast (congrArg (CFOriginalS2LeibnizTarget31 F) i.property)).trans
    (cfOriginalS2ClusterFin31 F L).symm

theorem cfOriginalS2UnmarkedFibre_subsingleton31 (i : CFOriginalS2OutsideAxis31 F L h)
    (hn : (cfOriginalS2OutsidePair31 F L h i).2 ≠ none) :
    Subsingleton (CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) := by
  cases he : (cfOriginalS2OutsidePair31 F L h i).2 with
  | none => first | exact (hn he).elim | exact (hn rfl).elim
  | some q =>
    change Subsingleton {_u : Unit // ¬inside F.aerials F.grounds q}
    infer_instance

def cfOriginalS2MarkedChoiceEquiv31 :
    (CFOriginalS2OutsideMarkedAxis31 F L h → Fin (F.aerials.card+F.grounds.card)) ≃
      ((i : CFOriginalS2OutsideAxis31 F L h) →
        CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) where
  toFun f i :=
    if hi : (cfOriginalS2OutsidePair31 F L h i).2 = none then
      (cfOriginalS2MarkedFibre_equiv31 F L h ⟨i,hi⟩).symm (f ⟨i,hi⟩)
    else (cfOriginalS2ActualLeibnizIndex31 F L h) (cfOriginalS2ActualOutsideLifts31 F L h) i
  invFun g i := (cfOriginalS2MarkedFibre_equiv31 F L h i) (g i.val)
  left_inv f := by
    funext i
    simp only [dif_pos i.property,Equiv.apply_symm_apply]
  right_inv g := by
    funext i
    by_cases hi : (cfOriginalS2OutsidePair31 F L h i).2 = none
    · simp only [dif_pos hi,Equiv.symm_apply_apply]
    · simp only [dif_neg hi]
      letI := cfOriginalS2UnmarkedFibre_subsingleton31 F L h i hi
      exact Subsingleton.elim _ _

def cfOriginalS2OutsideOrderedChoices31 :
    (Fin (cfOriginalS2OutsideMarkedSlots31 F L h).length → Fin (F.aerials.card+F.grounds.card)) ≃
      ((i : CFOriginalS2OutsideAxis31 F L h) →
        CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :=
  (Equiv.arrowCongr (cfOriginalS2OutsideMarkedSlots_equiv31 F L h) (Equiv.refl _)).trans
    (cfOriginalS2MarkedChoiceEquiv31 F L h)

#print axioms cfOriginalS2MarkedFibre_equiv31
#print axioms cfOriginalS2UnmarkedFibre_subsingleton31
#print axioms cfOriginalS2MarkedChoiceEquiv31
#print axioms cfOriginalS2OutsideOrderedChoices31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
