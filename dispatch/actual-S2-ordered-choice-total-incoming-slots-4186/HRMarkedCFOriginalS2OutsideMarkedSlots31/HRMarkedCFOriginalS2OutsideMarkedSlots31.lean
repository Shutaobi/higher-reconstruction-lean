import HigherReconstruction.HRMarkedCFActualFactorIncomingSlots31
import HigherReconstruction.HRMarkedCFOriginalS2MarkedGround31

/-! The actual selected quotient graph's incoming order at its marked
ground is in bijection with the precise original outside axes whose
parent targets must be refilled in the cluster. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

abbrev CFOriginalS2OutsideMarkedAxis31 :=
  {i : CFOriginalS2OutsideAxis31 F L h // (cfOriginalS2OutsidePair31 F L h i).2 = none}

def cfOriginalS2OutsideMarkedSlots31 : List (CFOriginalS2OutsideAxis31 F L h) :=
  cfActualFactorIncomingSlots31 (cfActualOutsideFactor31 F L h).factor
    (.inr (cfOriginalS2MarkedGround31 F L))

theorem cfOriginalS2OutsideMarkedSlots_mem31 (i : CFOriginalS2OutsideAxis31 F L h) :
    i ∈ cfOriginalS2OutsideMarkedSlots31 F L h ↔
      (cfOriginalS2OutsidePair31 F L h i).2 = none :=
  (cfActualFactorIncomingSlots_mem31 _ _ i).trans
    (cfOriginalS2OutsideTarget_none_iff31 F L h i).symm

theorem cfOriginalS2OutsideMarkedSlots_nodup31 :
    (cfOriginalS2OutsideMarkedSlots31 F L h).Nodup :=
  cfActualFactorIncomingSlots_nodup31 _ _

def cfOriginalS2OutsideMarkedSlots_equiv31 :
    Fin (cfOriginalS2OutsideMarkedSlots31 F L h).length ≃ CFOriginalS2OutsideMarkedAxis31 F L h := by
  let l := cfOriginalS2OutsideMarkedSlots31 F L h
  refine Equiv.ofBijective (fun j : Fin l.length => ⟨l.get j,
    (cfOriginalS2OutsideMarkedSlots_mem31 F L h (l.get j)).mp
      (List.mem_iff_get.mpr ⟨j,rfl⟩)⟩) ?_
  constructor
  · intro i j e
    exact List.nodup_iff_injective_get.mp (cfOriginalS2OutsideMarkedSlots_nodup31 F L h)
      (congrArg Subtype.val e)
  · intro a
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp
      ((cfOriginalS2OutsideMarkedSlots_mem31 F L h a.val).mpr a.property)
    exact ⟨i,Subtype.ext hi⟩

#print axioms cfOriginalS2OutsideMarkedSlots_mem31
#print axioms cfOriginalS2OutsideMarkedSlots_nodup31
#print axioms cfOriginalS2OutsideMarkedSlots_equiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
