import HROriginalKMClosedFibrePairSwapRing
import HROriginalKMCechLocalizationNilPrincipal
import HROriginalKMActualClosedVNilradical

/-! A nilpotent of any actual pair used in the closed fibre Čech
row belongs to its literal nil generator ideal along either
V-side leg. This is on the unreduced original pair. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs HROriginalKMClosedVSpecialization HROriginalKMSixArcPairPrincipal
open HROriginalPublishedNamedFibre HigherReconstruction.HROriginalKMCechLocalizationNil
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedActualPairNilChart (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)
local instance closedActualPairNilPair (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

theorem originalClosedFibrePair_nil_mem_first (r : Fin 5) (b : Option (Fin 5))
    (x : originalSixFieldPair K c i hi (residue c) (some r) b) (hx : IsNilpotent x) :
    x ∈ actualClosedFibreCechNilFirst K c i hi r b :=
  cechAway_nilpotent_mem_span (originalSixFieldPairFstDen K c i hi (residue c) (some r) b)
    (originalClosedVNilGenerator K c i hi r) (originalSixFieldPairFst K c i hi (residue c) (some r) b)
    (originalSixFieldPairFstEquiv K c i hi (residue c) (some r) b)
    (originalSixFieldPairFstEquiv_read K c i hi (residue c) (some r) b)
    (fun y hy => (originalClosedV_isNilpotent_iff K c i hi r y).mp hy) x hx

theorem originalClosedFibrePair_nil_mem_second (r t : Fin 5)
    (x : originalSixFieldPair K c i hi (residue c) (some r) (some t)) (hx : IsNilpotent x) :
    x ∈ actualClosedFibreCechNilSecond K c i hi r t := by
  let E := originalSixFieldPairFstEquiv K c i hi (residue c) (some t) (some r)
  let S := publishedClosedFibrePairSwapRing K c i hi (some r) (some t)
  refine cechAway_nilpotent_mem_span (originalSixFieldPairFstDen K c i hi (residue c) (some t) (some r))
    (originalClosedVNilGenerator K c i hi t) (originalSixFieldPairSnd K c i hi (residue c) (some r) (some t))
    (E.trans S) ?_ (fun y hy => (originalClosedV_isNilpotent_iff K c i hi t y).mp hy) x hx
  intro a
  change S (E (algebraMap _ _ a)) = _
  have h := originalSixFieldPairFstEquiv_read K c i hi (residue c) (some t) (some r) a
  rw [h]
  exact publishedClosedFibrePairSwapRing_fst K c i hi (some r) (some t) a

#print axioms originalClosedFibrePair_nil_mem_first
#print axioms originalClosedFibrePair_nil_mem_second
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
