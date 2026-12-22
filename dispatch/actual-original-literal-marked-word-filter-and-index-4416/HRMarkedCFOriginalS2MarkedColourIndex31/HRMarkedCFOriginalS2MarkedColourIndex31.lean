import HigherReconstruction.HRMarkedCFOriginalS2ActualRefilledTargets31

/-! The literal colours and the literal original marked arcs use the
same Fin index. The Fin casts below change length evidence only, not
the position in the actual incoming list. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} (c : CFOriginalS2OutsideAxis31 F L h → Option I)

theorem cfOriginalS2OutsideMarkColours_get31
    (j : Fin (cfOriginalS2OutsideMarkColours31 F L h c).length) :
    (cfOriginalS2OutsideMarkColours31 F L h c).get j =
      c (((cfOriginalS2OutsideColourSlotsEquiv31 F L h c) j).val) := by
  let l := cfOriginalS2OutsideMarkedSlots31 F L h
  let len : (l.map c).length = l.length := List.length_map c
  change (l.map c).get j = c (l.get (Fin.cast len j))
  simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem cfOriginalS2OutsideMarkSlots_ofFn31 :
    cfOriginalS2OutsideMarkedSlots31 F L h =
      List.ofFn (fun j : Fin (cfOriginalS2OutsideMarkColours31 F L h c).length =>
        ((cfOriginalS2OutsideColourSlotsEquiv31 F L h c) j).val) := by
  let l := cfOriginalS2OutsideMarkedSlots31 F L h
  let len : (l.map c).length = l.length := List.length_map c
  have eq : l.length = (List.ofFn (fun j : Fin (l.map c).length =>
      l.get (Fin.cast len j))).length := by rw [List.length_ofFn,len]
  change l = List.ofFn (fun j : Fin (l.map c).length => l.get (Fin.cast len j))
  apply List.ext_get eq
  intro i h1 h2
  simp only [List.get_eq_getElem,List.getElem_ofFn,Fin.val_cast]

#print axioms cfOriginalS2OutsideMarkColours_get31
#print axioms cfOriginalS2OutsideMarkSlots_ofFn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
