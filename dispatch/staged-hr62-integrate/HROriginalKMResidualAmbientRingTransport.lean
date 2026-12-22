import HROriginalKMResidualAmbientFrameSlots
import D5GeoKMOriginalResidualAmbientRefinement

/-!
Exact raw localization refinements and switches before imposing any
residual graph equations.  Enlarging to the same literal slot open
commutes with switching, and composition switches just the XOR.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientRingTransport

universe u
variable (K : Type u) [Field K]

theorem ambientRefine_id (J : Finset (Fin 4)) (h : J ⊆ J) :
    ambientOverlapRefinement K J J h = RingHom.id (AmbientOverlap K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply RingHom.ext
  intro a
  exact ambientOverlapRefinement_read K J J h a

theorem ambientRefine_comp (I J L : Finset (Fin 4)) (h : I ⊆ J) (k : J ⊆ L) :
    (ambientOverlapRefinement K J L k).comp (ambientOverlapRefinement K I J h) =
      ambientOverlapRefinement K I L (h.trans k) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K I))
  apply RingHom.ext
  intro a
  change ambientOverlapRefinement K J L k (ambientOverlapRefinement K I J h (ambientOpen K I a)) =
    ambientOverlapRefinement K I L (h.trans k) (ambientOpen K I a)
  rw [ambientOverlapRefinement_read, ambientOverlapRefinement_read, ambientOverlapRefinement_read]

private theorem emptyAmbientSwitch (J : Finset (Fin 4)) :
    partialAmbientSwitch K J ∅ = RingHom.id (AmbientOverlap K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    exact partialAmbientSwitch_C K J ∅ a
  · intro j
    change partialAmbientSwitch K J ∅ (ratioCoordinate K J j) = ratioCoordinate K J j
    simp only [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, Finset.notMem_empty, if_false]

def rawAmbientTransport (I J L : Finset (Fin 4)) (h : I ⊆ J) :
    AmbientOverlap K I →+* AmbientOverlap K J :=
  (partialAmbientSwitch K J L).comp (ambientOverlapRefinement K I J h)

theorem rawAmbientTransport_id (J L : Finset (Fin 4)) (h : J ⊆ J) (hL : L = ∅) :
    rawAmbientTransport K J J L h = RingHom.id (AmbientOverlap K J) := by
  rw [hL, rawAmbientTransport, emptyAmbientSwitch, ambientRefine_id, RingHom.id_comp]

theorem rawAmbientTransport_comp (I J N L M : Finset (Fin 4))
    (h : I ⊆ J) (k : J ⊆ N) (hL : L ⊆ J) :
    (rawAmbientTransport K J N M k).comp (rawAmbientTransport K I J L h) =
      rawAmbientTransport K I N (switchXor L M) (h.trans k) := by
  apply RingHom.ext
  intro a
  change partialAmbientSwitch K N M
      (ambientOverlapRefinement K J N k (partialAmbientSwitch K J L (ambientOverlapRefinement K I J h a))) =
    partialAmbientSwitch K N (switchXor L M) (ambientOverlapRefinement K I N (h.trans k) a)
  have hNat := DFunLike.congr_fun (ambientOverlapRefinement_switch K J N L k hL)
    (ambientOverlapRefinement K I J h a)
  change ambientOverlapRefinement K J N k
      (partialAmbientSwitch K J L (ambientOverlapRefinement K I J h a)) =
    partialAmbientSwitch K N L
      (ambientOverlapRefinement K J N k (ambientOverlapRefinement K I J h a)) at hNat
  have hRef := DFunLike.congr_fun (ambientRefine_comp K I J N h k) a
  change ambientOverlapRefinement K J N k (ambientOverlapRefinement K I J h a) =
    ambientOverlapRefinement K I N (h.trans k) a at hRef
  rw [hNat, hRef]
  exact DFunLike.congr_fun (partialAmbientSwitch_xor_comp K N L M (hL.trans k)) _

#print axioms ambientRefine_id
#print axioms ambientRefine_comp
#print axioms rawAmbientTransport_id
#print axioms rawAmbientTransport_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientRingTransport
