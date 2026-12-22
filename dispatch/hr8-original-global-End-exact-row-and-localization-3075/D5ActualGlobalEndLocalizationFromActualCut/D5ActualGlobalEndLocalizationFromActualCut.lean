import D5ActualEndCoverVerticalSquares
import D5ActualAffineEndCoverRowExact
import D5ActualEqualizerLocalization
import D5ActualFiniteProductLocalization

/-! End(T) localizes to the endomorphisms on the same actual affine
cut W, via the two exact finite rows of the original and cut charts.
This is the real evaluation map, not the pushed global End equivalence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} [Fintype I] [DecidableEq I]
variable {B : Type u} [CommRing B] {W : X.Opens}

theorem nativeActualGlobalEnd_eval_localizes_from_actual_cut
    (a : B →+* chartRing (⊤ : X.Opens)) (S : Submonoid B)
    (U V : I → X.Opens) (le : ∀ i, V i ≤ U i) (hW : ∀ i, V i ≤ W)
    (coverU : (⨆ i, U i) = ⊤) (coverV : W ≤ ⨆ i, V i)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (E : ∀ i, NativeOriginalAtlasOverlapData T (V i) (V i))
    (O : ∀ i j, NativeOriginalAtlasOverlapData T (U i) (U j))
    (P : ∀ i j, NativeOriginalAtlasOverlapData T (V i) (V j))
    (F : NativeOriginalAtlasOverlapData T W W)
    (chartLoc : ∀ i,
      letI : Module B (NativeActualEndOnOpen T (U i)) := nativeActualEndOnOpenBaseModule a (U i) T
      letI : Module B (NativeActualEndOnOpen T (V i)) := nativeActualEndOnOpenBaseModule a (V i) T
      IsLocalizedModule S ((D i).chartEndRestrictLinear a (le i)))
    (pairLoc : ∀ i j,
      letI : Module B (NativeActualEndOnOpen T (U i ⊓ U j)) :=
        nativeActualEndOnOpenBaseModule a (U i ⊓ U j) T
      letI : Module B (NativeActualEndOnOpen T (V i ⊓ V j)) :=
        nativeActualEndOnOpenBaseModule a (V i ⊓ V j) T
      IsLocalizedModule S ((O i j).itsIntersection.chartEndRestrictLinear a
        (show V i ⊓ V j ≤ U i ⊓ U j from inf_le_inf (le i) (le j)))) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
    IsLocalizedModule S (nativeActualGlobalEnd_evalAlg a W T).toLinearMap := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  let U₂ (p : I × I) := U p.1 ⊓ U p.2
  let V₂ (p : I × I) := V p.1 ⊓ V p.2
  let h₂ (p : I × I) : V₂ p ≤ U₂ p := inf_le_inf (le p.1) (le p.2)
  let D₂ (p : I × I) : NativeOriginalAtlasOverlapData T (U₂ p) (U₂ p) :=
    (O p.1 p.2).itsIntersection
  letI (i : I) : Module B (NativeActualEndOnOpen T (U i)) := nativeActualEndOnOpenBaseModule a (U i) T
  letI (i : I) : Module B (NativeActualEndOnOpen T (V i)) := nativeActualEndOnOpenBaseModule a (V i) T
  letI (p : I × I) : Module B (NativeActualEndOnOpen T (U₂ p)) := nativeActualEndOnOpenBaseModule a (U₂ p) T
  letI (p : I × I) : Module B (NativeActualEndOnOpen T (V₂ p)) := nativeActualEndOnOpenBaseModule a (V₂ p) T
  let i := nativeActualGlobalEndCoverEntry a U T
  let i' := nativeActualAffineEndCoverEntry F a V hW
  let d := nativeActualAffineEndCoverDifference a U D
  let d' := nativeActualAffineEndCoverDifference a V E
  let v := nativeActualEndCoverVertical a U V le D
  let p := nativeActualEndCoverVertical a U₂ V₂ h₂ D₂
  have vLoc : IsLocalizedModule S v :=
    actualFiniteRestrictions_isLocalizedModule S (fun i => (D i).chartEndRestrictLinear a (le i)) chartLoc
  have pLoc : IsLocalizedModule S p :=
    actualFiniteRestrictions_isLocalizedModule S (fun p => (D₂ p).chartEndRestrictLinear a (h₂ p))
      (fun p => pairLoc p.1 p.2)
  exact actualEqualizer_isLocalizedModule_of_exact_rows S i i' d d'
    (nativeActualGlobalEnd_evalAlg a W T).toLinearMap v p
    (nativeActualGlobalEndCoverEntry_exact a U coverU D O)
    (nativeActualAffineEndCoverEntry_exact F a V hW coverV E P)
    (nativeActualGlobalEndCoverEntry_injective a U coverU D)
    (nativeActualAffineEndCoverEntry_injective F a V hW coverV)
    (nativeActualEndCoverVertical_entry a U V le hW D F)
    (nativeActualEndCoverVertical_difference a U V le D E O) vLoc pLoc

#print axioms nativeActualGlobalEnd_eval_localizes_from_actual_cut
end HigherReconstruction.D5ActualAffine
end
