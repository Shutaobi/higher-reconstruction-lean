import D5ActualAffineCBHTraceRepDeltaTestRead
import D5ActualAffineCBHTraceRepCornerEntry
import D5ActualAffineCBHRepDeltaGaugePoint
import D5ActualAffineCBHRepDeltaGaugeExtendingFixed

/-! Exact relative invariance, tested on arbitrary commutative
algebras over the same trace base, not only geometric field points.
No identification with a wire family or with an endomorphism algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
variable (K : Type u) [Field K] [CharZero K]
variable {S : Type v} [CommRing S] [Algebra (ActualCBHAffineTraceBase K) S]
variable (x : TestPoint (traceParam K) S) (g : BlockGauge S)

theorem traceTestPiRead_gauge_eq :
    traceTestPiRead K (gaugePoint x g) =
      (deltaConjHom (R := ActualCBHAffineTraceBase K) g.val).comp (traceTestPiRead K x) := by
  let f : Mat S →ₐ[ActualCBHAffineTraceBase K] Mat S := deltaConjHom g.val
  change traceTestPiRead K (gaugePoint x g) = f.comp (traceTestPiRead K x)
  apply traceMarked_ext_on_actual_marks K
  · intro v
    calc
      _ = E S v := traceTestPiRead_vertex K (gaugePoint x g) v
      _ = f (E S v) := (deltaConjHom_fixes (R := ActualCBHAffineTraceBase K) g.val _ (g.property v)).symm
      _ = _ := congrArg f (traceTestPiRead_vertex K x v).symm
  · intro a
    calc
      _ = (gaugePoint x g).arrow (.finite a) := traceTestPiRead_arrow K (gaugePoint x g) a
      _ = f (x.arrow (.finite a)) := gaugePoint_arrow x g (.finite a)
      _ = _ := congrArg f (traceTestPiRead_arrow K x a).symm
  · calc
      _ = (gaugePoint x g).arrow .out := traceTestPiRead_out K (gaugePoint x g)
      _ = f (x.arrow .out) := gaugePoint_arrow x g .out
      _ = _ := congrArg f (traceTestPiRead_out K x).symm
  · calc
      _ = (gaugePoint x g).arrow .back := traceTestPiRead_back K (gaugePoint x g)
      _ = f (x.arrow .back) := gaugePoint_arrow x g .back
      _ = _ := congrArg f (traceTestPiRead_back K x).symm

theorem traceRepCornerEntry_testGauge (a : TraceExtendingCorner K) :
    pointRead (gaugePoint x g) (traceRepCornerEntry K a) =
      pointRead x (traceRepCornerEntry K a) := by
  let M := traceTestPiRead K x a.val
  have hL : E S none * M = M := by
    simpa only [map_mul, traceTestPiRead_none] using congrArg (traceTestPiRead K x) a.property.1
  have hR : M * E S none = M := by
    simpa only [map_mul, traceTestPiRead_none] using congrArg (traceTestPiRead K x) a.property.2
  calc
    _ = traceTestPiRead K (gaugePoint x g) a.val 0 0 := rfl
    _ = deltaConjHom (R := ActualCBHAffineTraceBase K) g.val M 0 0 :=
      congrArg (fun N : Mat S => N 0 0) (AlgHom.congr_fun (traceTestPiRead_gauge_eq K x g) a.val)
    _ = M 0 0 := congrArg (fun N : Mat S => N 0 0)
      (gauge_fixes_extendingMatrix (R := ActualCBHAffineTraceBase K) g M hL hR)
    _ = _ := rfl

#print axioms traceTestPiRead_gauge_eq
#print axioms traceRepCornerEntry_testGauge
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
