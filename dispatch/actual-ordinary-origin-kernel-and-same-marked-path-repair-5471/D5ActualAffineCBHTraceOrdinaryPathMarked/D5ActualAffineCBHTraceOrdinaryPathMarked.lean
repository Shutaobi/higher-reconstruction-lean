import D5ActualAffineCBHTraceOrdinaryOriginTower
import D5ActualAffineCBHExtendedRestrictScalars

/-! Specialize the actual relative trace path algebra to its
ordinary zero-moment quotient, with every original mark intact. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
private def remoment {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    {b c : Weyl.Vec R} (h : b = c) (D : Extended c A) : Extended b A :=
  h.symm ▸ D

private theorem remoment_marks {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    {b c : Weyl.Vec R} (h : b = c) (D : Extended c A) :
    (remoment h D).E = D.E ∧ (remoment h D).X = D.X ∧
      (remoment h D).U = D.U ∧ (remoment h D).Z = D.Z := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

variable (K : Type u) [Field K] [CharZero K]

abbrev TraceOrdinaryPi := Pi (fun _ : Option V => (0 : K))

def ordinaryZeroPathMarked : Extended (fun _ : Fin 5 => (0 : K)) (TraceOrdinaryPi K) :=
  markedFromCartan (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K)

local instance traceOrdinaryPi_origin_field : Algebra (ActualCBHAffineTraceBase K) K :=
  traceOriginFieldAlgebra K

local instance traceOrdinaryPi_origin_alg :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)

local instance (priority := 2000) traceOrdinaryPi_ground_action : SMul K (TraceOrdinaryPi K) :=
  (inferInstance : Algebra K (TraceOrdinaryPi K)).toSMul

local instance (priority := 2000) traceOrdinaryPi_origin_action :
    SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  (traceOrdinaryPi_origin_alg K).toSMul

local instance traceOrdinaryPi_origin_tower :
    IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryPi K) :=
  traceOriginTower K (TraceOrdinaryPi K)

private theorem traceOrdinaryPi_cartan_zero :
    (fun j : Fin 5 => algebraMap (ActualCBHAffineTraceBase K) K (originalCBHTraceCartanRead K j)) =
      (fun _ => 0) :=
  funext (traceOrdinaryOrigin_Cartan K)

def traceOrdinaryPathMarked :
    Extended (originalCBHTraceCartanRead K) (TraceOrdinaryPi K) :=
  extendedRestrictScalars (S := K) (originalCBHTraceCartanRead K)
    (remoment (traceOrdinaryPi_cartan_zero K) (ordinaryZeroPathMarked K))

theorem traceOrdinaryPathMarked_marks :
    (traceOrdinaryPathMarked K).E = (ordinaryZeroPathMarked K).E ∧
      (traceOrdinaryPathMarked K).X = (ordinaryZeroPathMarked K).X ∧
      (traceOrdinaryPathMarked K).U = (ordinaryZeroPathMarked K).U ∧
      (traceOrdinaryPathMarked K).Z = (ordinaryZeroPathMarked K).Z :=
  remoment_marks (traceOrdinaryPi_cartan_zero K) (ordinaryZeroPathMarked K)


#print axioms traceOrdinaryPathMarked_marks
end AffinePresentation
