import D5ActualEndCoverVerticalMaps
import D5ActualGlobalEndCoverRowExact

/-! Both relative degree-zero End comparison squares commute through
the actual same-sheaf restrictions before and after taking the cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} {W : X.Opens}
variable {B : Type u} [CommRing B]

theorem nativeActualEndCoverVertical_entry
    (a : B →+* chartRing (⊤ : X.Opens)) (U V : I → X.Opens) (le : ∀ i, V i ≤ U i)
    (hW : ∀ i, V i ≤ W)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (F : NativeOriginalAtlasOverlapData T W W) (f : End T) :
    nativeActualEndCoverVertical a U V le D (nativeActualGlobalEndCoverEntry a U T f) =
      nativeActualAffineEndCoverEntry F a V hW (nativeActualGlobalEnd_evalAlg a W T f) := by
  funext i
  exact ((D i).chartEndRestrictLinear_same_global a (le i) f).trans
    (F.chartEndRestrictLinear_same_global a (hW i) f).symm

theorem nativeActualEndCoverVertical_difference
    (a : B →+* chartRing (⊤ : X.Opens)) (U V : I → X.Opens) (le : ∀ i, V i ≤ U i)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (E : ∀ i, NativeOriginalAtlasOverlapData T (V i) (V i))
    (O : ∀ i j, NativeOriginalAtlasOverlapData T (U i) (U j))
    (f : ∀ i, NativeActualEndOnOpen T (U i)) :
    nativeActualEndCoverVertical a
      (fun p : I × I => U p.1 ⊓ U p.2) (fun p => V p.1 ⊓ V p.2)
      (fun p => inf_le_inf (le p.1) (le p.2)) (fun p => (O p.1 p.2).itsIntersection)
      (nativeActualAffineEndCoverDifference a U D f) =
    nativeActualAffineEndCoverDifference a V E (nativeActualEndCoverVertical a U V le D f) := by
  funext p
  let h : V p.1 ⊓ V p.2 ≤ U p.1 ⊓ U p.2 := inf_le_inf (le p.1) (le p.2)
  let P := (O p.1 p.2).itsIntersection
  rw [nativeActualEndCoverVertical_apply, nativeActualAffineEndCoverDifference_apply,
    nativeActualAffineEndCoverDifference_apply, nativeActualEndCoverVertical_apply,
    nativeActualEndCoverVertical_apply]
  rw [map_sub]
  have left : P.chartEndRestrictLinear a h ((D p.1).chartEndRestrictLinear a inf_le_left (f p.1)) =
      (E p.1).chartEndRestrictLinear a inf_le_left ((D p.1).chartEndRestrictLinear a (le p.1) (f p.1)) :=
    ((D p.1).chartEndRestrictLinear_comp P a inf_le_left h (f p.1)).trans
      ((D p.1).chartEndRestrictLinear_comp (E p.1) a (le p.1) inf_le_left (f p.1)).symm
  have right : P.chartEndRestrictLinear a h ((D p.2).chartEndRestrictLinear a inf_le_right (f p.2)) =
      (E p.2).chartEndRestrictLinear a inf_le_right ((D p.2).chartEndRestrictLinear a (le p.2) (f p.2)) :=
    ((D p.2).chartEndRestrictLinear_comp P a inf_le_right h (f p.2)).trans
      ((D p.2).chartEndRestrictLinear_comp (E p.2) a (le p.2) inf_le_right (f p.2)).symm
  exact congrArg₂ Sub.sub left right

#print axioms nativeActualEndCoverVertical_entry
#print axioms nativeActualEndCoverVertical_difference
end HigherReconstruction.D5ActualAffine
end
