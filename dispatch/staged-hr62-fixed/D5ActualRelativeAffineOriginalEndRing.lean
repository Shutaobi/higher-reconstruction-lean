import D5ActualRelativeAffineOriginalEnd
import D5ActualSameOriginalAffineEndRingEquiv

/-! Extend every labelled original end, preserving the four
ring operations and carrying the original chosen free projector.
The extension is intertwined by the unique comparison of the
same old U, in the original orientation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T V : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
variable (base : η.IsActualAffineBaseChange W)

def originalEndRingOnAffine :
    Module.End (X.presheaf.obj (op W)) (chartSections W U) →+*
      Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) T) where
  toFun := η.originalEndOnAffine W base
  map_zero' := (η.originalEndOnAffine_unique W base 0 0 (fun x => by
    change (0 : chartSections (g ⁻¹ᵁ W) T) = η.nat.app (op W) (0 : chartSections W U)
    exact (map_zero (η.nat.app (op W)).hom).symm)).symm
  map_one' := (η.originalEndOnAffine_unique W base 1 1 (fun _ => rfl)).symm
  map_add' f k := (η.originalEndOnAffine_unique W base (f+k)
    (η.originalEndOnAffine W base f + η.originalEndOnAffine W base k) (fun x => by
      rw [LinearMap.add_apply, η.originalEndOnAffine_reads, η.originalEndOnAffine_reads, LinearMap.add_apply]
      exact ((η.nat.app (op W)).hom.map_add _ _).symm)).symm
  map_mul' f k := (η.originalEndOnAffine_unique W base (f*k)
    (η.originalEndOnAffine W base f * η.originalEndOnAffine W base k) (fun x => by
      change η.originalEndOnAffine W base f (η.originalEndOnAffine W base k (η.nat.app (op W) x)) =
        η.nat.app (op W) (f (k x))
      rw [η.originalEndOnAffine_reads, η.originalEndOnAffine_reads])).symm

theorem originalEndRingOnAffine_reads_mark
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X) :
    η.originalEndRingOnAffine W base (evalLinear W U (p ≫ j)) =
      actualPullbackOldAffineMark W j p η base :=
  (η.originalEndOnAffine_unique W base (evalLinear W U (p ≫ j)) _
    (actualPullbackOldAffineMark_reads W j p η base)).symm

theorem originalEndRingOnAffine_compare
    (θ : NativeActualRelativeSectionUnit g U V) (base' : θ.IsActualAffineBaseChange W)
    (f : Module.End (X.presheaf.obj (op W)) (chartSections W U)) :
    actualSameOriginalAffineEndRingEquiv W η θ base base' (η.originalEndRingOnAffine W base f) =
      θ.originalEndRingOnAffine W base' f := by
  apply LinearMap.ext
  intro y
  let e := actualSameOriginalAffinePullbackIso W η θ base base'
  have ht := actualSameOriginalAffinePullbackIso_intertwines W η θ base base' f
    (η.originalEndOnAffine W base f) (θ.originalEndOnAffine W base' f)
    (η.originalEndOnAffine_reads W base f) (θ.originalEndOnAffine_reads W base' f)
  have hv := LinearMap.congr_fun ht (e.symm y)
  change e (η.originalEndOnAffine W base f (e.symm y)) =
    θ.originalEndOnAffine W base' f (e (e.symm y)) at hv
  rw [e.apply_symm_apply] at hv
  exact hv

#print axioms originalEndRingOnAffine
#print axioms originalEndRingOnAffine_reads_mark
#print axioms originalEndRingOnAffine_compare
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
