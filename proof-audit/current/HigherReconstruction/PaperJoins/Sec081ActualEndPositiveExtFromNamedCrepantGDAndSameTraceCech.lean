import D5ActualCechSignedTraceComparison
import D5ActualCechOriginalHZeroAlgebra
import HigherReconstruction.GMResolve
import HigherReconstruction.D5GeoCechPositive

noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

-- Pure carrier-level transport of exactness: no competing dependent chart scalar
-- instances occur in this proof.
theorem exactOfTracePointSquares81
    {E0 E1 E2 F0 F1 F2 : Type u} [Zero E2] [Zero F2]
    (e0 : E0 ≃ F0) (e1 : E1 ≃ F1) (e2 : E2 ≃ F2)
    (d0 : E0 → E1) (d1 : E1 → E2) (g0 : F0 → F1) (g1 : F1 → F2)
    (ez : e2 0 = 0)
    (h0 : ∀ x, g0 (e0 x) = e1 (d0 x))
    (h1 : ∀ x, g1 (e1 x) = e2 (d1 x))
    (ex : Function.Exact d0 d1) : Function.Exact g0 g1 := by
  intro y
  change g1 y = 0 ↔ ∃ w, g0 w = y
  constructor
  · intro hy
    let x := e1.symm y
    have hy' : e1 x = y := e1.apply_symm_apply y
    have hx : d1 x = 0 := by
      apply e2.injective
      calc
        e2 (d1 x) = g1 (e1 x) := (h1 x).symm
        _ = g1 y := congrArg g1 hy'
        _ = 0 := hy
        _ = e2 0 := ez.symm
    obtain ⟨w, hw⟩ := (ex x).mp hx
    exact ⟨e0 w, (h0 w).trans ((congrArg e1 hw).trans hy')⟩
  · rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := e0.surjective w
    have h : d1 (d0 x) = 0 := (ex (d0 x)).mpr ⟨x, rfl⟩
    calc
      g1 y = g1 (g0 (e0 x)) := congrArg g1 hw.symm
      _ = g1 (e1 (d0 x)) := congrArg g1 (h0 x)
      _ = e2 (d1 (d0 x)) := h1 (d0 x)
      _ = e2 0 := congrArg e2 h
      _ = 0 := ez

variable {X : Scheme.{u}} {m : ℕ} {U : Fin m→X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]
variable (P : NativeActualCechLocalizedFaces U T) (a : B→+*chartRing (⊤ : X.Opens))

abbrev NativeActualSignedTracePositiveCoh81 (n : ℕ) :=
  letI : ∀ s,Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  Coh (R := B) (P.signedTraceDualDelta a n) (P.signedTraceDualDelta a (n+1))

theorem actualSignedTracePositiveCohVanishOnOwnEndRows81 (n : ℕ)
    (ex : Function.Exact (P.signedEndDelta a n) (P.signedEndDelta a (n+1))) :
    Subsingleton (P.NativeActualSignedTracePositiveCoh81 a n) := by
  letI : ∀ s,Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s,Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  let z (k : ℕ) : Slots (NativeActualCechEndSlot U T) k ≃ₗ[B]
      Slots (NativeActualCechCovectorSlot U T) k := P.traceDegreeEquiv a k
  have hex : Function.Exact (P.signedTraceDualDelta a n)
      (P.signedTraceDualDelta a (n+1)) :=
    exactOfTracePointSquares81 (z n).toEquiv (z (n+1)).toEquiv (z (n+2)).toEquiv
      (P.signedEndDelta a n) (P.signedEndDelta a (n+1))
      (P.signedTraceDualDelta a n) (P.signedTraceDualDelta a (n+1))
      ((z (n+2)).map_zero)
      (P.traceSignedDelta_commute a n) (P.traceSignedDelta_commute a (n+1)) ex
  exact vanishes (R := B) (f := P.signedTraceDualDelta a n)
    (g := P.signedTraceDualDelta a (n+1)) hex

def NativeActualPositiveGrothendieckDualityInput81 [IsNoetherianRing B]
    (fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite B (End T)) : Prop :=
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := fin
  ∀ n : ℕ, Nonempty (Depth.Trace.cochain B n (End T) ≃ P.NativeActualSignedTracePositiveCoh81 a n)

theorem originalActualFiniteEndAllPositiveExtFromOwnTraceCech81 [IsNoetherianRing B]
    (fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite B (End T))
    (gd : P.NativeActualPositiveGrothendieckDualityInput81 a fin)
    (ex : ∀ n : ℕ,Function.Exact (P.signedEndDelta a n) (P.signedEndDelta a (n+1))) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := fin
    ∀ n : ℕ, Subsingleton (Depth.Trace.cochain B n (End T)) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := fin
  intro n
  obtain ⟨E⟩ := gd n
  exact E.subsingleton_congr.mpr (P.actualSignedTracePositiveCohVanishOnOwnEndRows81 a n (ex n))

#print axioms exactOfTracePointSquares81
#print axioms actualSignedTracePositiveCohVanishOnOwnEndRows81
#print axioms NativeActualPositiveGrothendieckDualityInput81
#print axioms originalActualFiniteEndAllPositiveExtFromOwnTraceCech81
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
