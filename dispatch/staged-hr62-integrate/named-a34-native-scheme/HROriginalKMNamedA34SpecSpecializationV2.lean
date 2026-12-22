import HROriginalKMNamedA34SpecOpens
import D5GeoKMNamedNativePivot34ExactTransitionSquare

/-! The vertical specialization maps of the original A₃/A₄ overlap
are identified on both whole chart legs and on both horizontal
transitions. No abstract overlap is substituted for the actual opens. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34SpecSpecialization

open W4Universal UniversalResidual
open HROriginalKMPrincipalRingScheme HROriginalKMNamedA34SpecOpens
universe u

private theorem namedSpecOfCompEqual {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* D) (p : A →+* C) (q : C →+* D)
    (h : g.comp f = q.comp p) : exactSpecMap g ≫ exactSpecMap f =
      exactSpecMap q ≫ exactSpecMap p := by
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34ThirdNativeRing : CommRing (NativePivotAt c i (2 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 2)
local instance namedA34FourthNativeRing : CommRing (NativePivotAt c i (3 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 3)
local instance namedA34ThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedA34FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

local instance namedA34ThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34FourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

def namedA34ChartThirdRead : EAt K (2 : Fin 5) →+* ThirdPivot c i :=
  (nativeThirdNamedEquiv c i).toRingHom.comp (residualNative c i 2)

def namedA34ChartFourthRead : EAt K (3 : Fin 5) →+* FourthPivot c i :=
  (nativeFourthNamedEquiv c i).toRingHom.comp (residualNative c i 3)

def namedA34ChartThirdSpecialization :
    namedA34ThirdChart c i ⟶ Spec (CommRingCat.of (EAt K (2 : Fin 5))) :=
  exactSpecMap (namedA34ChartThirdRead c i)

def namedA34ChartFourthSpecialization :
    namedA34FourthChart c i ⟶ Spec (CommRingCat.of (EAt K (3 : Fin 5))) :=
  exactSpecMap (namedA34ChartFourthRead c i)

def namedA34PairThirdSpecialization :
    namedA34ThirdOverlap c i ⟶ Spec (CommRingCat.of (UniversalNamedA34ThirdOpen K)) :=
  exactSpecMap (namedA34SpecializeThird c i)

def namedA34PairFourthSpecialization :
    namedA34FourthOverlap c i ⟶ Spec (CommRingCat.of (UniversalNamedA34FourthOpen K)) :=
  exactSpecMap (namedA34SpecializeFourth c i)

theorem namedA34SpecThird_reads :
    namedA34ThirdLeg c i ≫ namedA34ChartThirdSpecialization c i =
      namedA34PairThirdSpecialization c i ≫ exactSpecMap (openSwitchedPivot K 2 NamedNativeA34Slots) :=
  namedSpecOfCompEqual (namedA34ChartThirdRead c i) (two34Open c i)
    (openSwitchedPivot K 2 NamedNativeA34Slots) (namedA34SpecializeThird c i)
    (RingHom.ext fun x => (namedA34SpecializeThird_read c i x).symm)

theorem namedA34SpecFourth_reads :
    namedA34FourthLeg c i ≫ namedA34ChartFourthSpecialization c i =
      namedA34PairFourthSpecialization c i ≫ exactSpecMap (openSwitchedPivot K 3 NamedNativeA34Slots) :=
  namedSpecOfCompEqual (namedA34ChartFourthRead c i) (three34Open c i)
    (openSwitchedPivot K 3 NamedNativeA34Slots) (namedA34SpecializeFourth c i)
    (RingHom.ext fun x => (namedA34SpecializeFourth_read c i x).symm)

variable [CharZero K]

theorem namedA34SpecTransition_commutes :
    namedA34PairFourthSpecialization c i ≫ exactSpecMap (universalNamedA34Transition K).toRingHom =
      (namedA34OverlapIso c i).hom ≫ namedA34PairThirdSpecialization c i :=
  namedSpecOfCompEqual (universalNamedA34Transition K).toRingHom (namedA34SpecializeFourth c i)
      (namedA34SpecializeThird c i) (actual_adjacent34_overlap c i).toRingHom
      (namedNativeA34_transition_square c i)

theorem namedA34SpecTransition_commutes_reverse :
    namedA34PairThirdSpecialization c i ≫ exactSpecMap (universalNamedA34Transition K).symm.toRingHom =
      (namedA34OverlapIso c i).inv ≫ namedA34PairFourthSpecialization c i :=
  namedSpecOfCompEqual (universalNamedA34Transition K).symm.toRingHom (namedA34SpecializeThird c i)
      (namedA34SpecializeFourth c i) (actual_adjacent34_overlap c i).symm.toRingHom
      (namedNativeA34_transition_square_reverse c i)

#print axioms namedA34SpecThird_reads
#print axioms namedA34SpecFourth_reads
#print axioms namedA34SpecTransition_commutes
#print axioms namedA34SpecTransition_commutes_reverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34SpecSpecialization
