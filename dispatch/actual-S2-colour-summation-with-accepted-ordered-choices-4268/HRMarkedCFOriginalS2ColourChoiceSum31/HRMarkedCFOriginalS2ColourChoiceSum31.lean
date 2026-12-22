import HigherReconstruction.HRMarkedCFActualFactorValues31
import HigherReconstruction.HRMarkedCFOriginalS2OutsideOrderedChoices31

/-! Exact reindexing from the real quotient graph's ordered list of
incoming colours to all original outside arrow lifts. The nonmarked
arrows are determined, and the marked arrows can be read individually. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} (c : CFOriginalS2OutsideAxis31 F L h → Option I)

abbrev cfOriginalS2OutsideMarkColours31 : List (Option I) :=
  cfActualFactorColourList31 (cfActualOutsideFactor31 F L h).factor c
    (.inr (cfOriginalS2MarkedGround31 F L))

def cfOriginalS2OutsideColourSlotsEquiv31 :
    Fin (cfOriginalS2OutsideMarkColours31 F L h c).length ≃
      CFOriginalS2OutsideMarkedAxis31 F L h :=
  (finCongr (List.length_map (as:=cfOriginalS2OutsideMarkedSlots31 F L h) c)).trans
    (cfOriginalS2OutsideMarkedSlots_equiv31 F L h)

abbrev CFOriginalS2OutsideChoiceFamily31 := (i : CFOriginalS2OutsideAxis31 F L h) →
  CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2

def cfOriginalS2OutsideColourChoicesEquiv31 :
    (Fin (cfOriginalS2OutsideMarkColours31 F L h c).length →
      Fin (F.aerials.card+F.grounds.card)) ≃ CFOriginalS2OutsideChoiceFamily31 F L h :=
  (Equiv.arrowCongr (cfOriginalS2OutsideColourSlotsEquiv31 F L h c) (Equiv.refl _)).trans
    (cfOriginalS2MarkedChoiceEquiv31 F L h)

theorem cfOriginalS2OutsideColourChoices_marked31
    (p : Fin (cfOriginalS2OutsideMarkColours31 F L h c).length →
      Fin (F.aerials.card+F.grounds.card)) (i : CFOriginalS2OutsideMarkedAxis31 F L h) :
    (cfOriginalS2MarkedFibre_equiv31 F L h i)
      ((cfOriginalS2OutsideColourChoicesEquiv31 F L h c) p i.val) =
      p ((cfOriginalS2OutsideColourSlotsEquiv31 F L h c).symm i) := by
  let e := cfOriginalS2OutsideColourSlotsEquiv31 F L h c
  let g : CFOriginalS2OutsideMarkedAxis31 F L h → Fin (F.aerials.card+F.grounds.card) :=
    fun j => p (e.symm j)
  change (cfOriginalS2MarkedChoiceEquiv31 F L h).symm
      ((cfOriginalS2MarkedChoiceEquiv31 F L h) g) i = g i
  exact congrFun ((cfOriginalS2MarkedChoiceEquiv31 F L h).symm_apply_apply g) i

def cfOriginalS2OutsideChoiceFintype31 : Fintype (CFOriginalS2OutsideChoiceFamily31 F L h) :=
  Fintype.ofEquiv _ (cfOriginalS2OutsideOrderedChoices31 F L h)

def cfOriginalS2OutsideChoiceSum31 {A : Type} [AddCommMonoid A]
    (w : CFOriginalS2OutsideChoiceFamily31 F L h → A) : A :=
  letI := cfOriginalS2OutsideChoiceFintype31 F L h
  ∑ j, w j

theorem cfOriginalS2OutsideColourChoices_sum31 {A : Type} [AddCommMonoid A]
    (w : (Fin (cfOriginalS2OutsideMarkColours31 F L h c).length →
      Fin (F.aerials.card+F.grounds.card)) → A) :
    (∑ p, w p) = cfOriginalS2OutsideChoiceSum31 F L h
      (fun u => w ((cfOriginalS2OutsideColourChoicesEquiv31 F L h c).symm u)) := by
  letI := cfOriginalS2OutsideChoiceFintype31 F L h
  let e := cfOriginalS2OutsideColourChoicesEquiv31 F L h c
  change (∑ p, w p) = ∑ u, w (e.symm u)
  simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp e (fun u => w (e.symm u)))

#print axioms cfOriginalS2OutsideColourSlotsEquiv31
#print axioms cfOriginalS2OutsideColourChoices_marked31
#print axioms cfOriginalS2OutsideColourChoices_sum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
