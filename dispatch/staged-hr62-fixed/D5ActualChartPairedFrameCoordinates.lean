import D5ActualChartFreeRetractLocalization
import Mathlib.LinearAlgebra.Prod

/-! Pair the same actual finite frame with itself. The two
coordinate lists are indexed disjointly; no coordinates, original
sections, structure rings or original restriction maps are changed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

def actualFramePairSumIndex (R : Type u) [CommRing R] (I : Type v) :
    ((I → R) × (I → R)) ≃ₗ[R] (I ⊕ I → R) where
  toFun z := Sum.elim z.1 z.2
  invFun x := (fun i => x (.inl i), fun i => x (.inr i))
  left_inv z := by cases z; rfl
  right_inv x := by
    funext k
    cases k with
    | inl i => rfl
    | inr i => rfl
  map_add' x y := by
    funext k
    cases k with
    | inl i => rfl
    | inr i => rfl
  map_smul' r x := by
    funext k
    cases k with
    | inl i => rfl
    | inr i => rfl

variable {X : Scheme.{u}} {T : X.Modules} {W : X.Opens} {I : Type v}

def nativeActualChartPairedFrameInclusion
    (P : NativeActualChartFreeRetract T W I) (V : X.Opens) (h : V ≤ W) :
    (chartSections V T × chartSections V T) →ₗ[chartRing V] ((I → chartRing V) × (I → chartRing V)) :=
  ((P.inclusion V h).comp (LinearMap.fst _ _ _)).prod
    ((P.inclusion V h).comp (LinearMap.snd _ _ _))

def nativeActualChartPairedFrameProjection
    (P : NativeActualChartFreeRetract T W I) (V : X.Opens) (h : V ≤ W) :
    ((I → chartRing V) × (I → chartRing V)) →ₗ[chartRing V] (chartSections V T × chartSections V T) :=
  ((P.projection V h).comp (LinearMap.fst _ _ _)).prod
    ((P.projection V h).comp (LinearMap.snd _ _ _))

theorem nativeActualChartPairedFrame_split (P : NativeActualChartFreeRetract T W I)
    (V : X.Opens) (h : V ≤ W) (z : chartSections V T × chartSections V T) :
    nativeActualChartPairedFrameProjection P V h (nativeActualChartPairedFrameInclusion P V h z) = z :=
  Prod.ext (P.split V h z.1) (P.split V h z.2)

#print axioms actualFramePairSumIndex
#print axioms nativeActualChartPairedFrame_split
end HigherReconstruction.D5ActualAffine
end
