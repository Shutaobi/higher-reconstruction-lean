import HigherReconstruction.DiagonalBRTVLiteralSuspendRightCochain31
import HigherReconstruction.DiagonalEnrichedBoundaries

/-! The same right shift carries original boundary differences
to original boundary differences. This is the cohomology bridge
for the actual degree-one connecting morphism, not an abstract
postulated suspension identification. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses (cls cls_eq)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A} (U : Label f) (Q : Factor A f)
private abbrev literalSuspRightClassTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalSuspRightClassTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "Q₁" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSuspendRightClassCongr31 (x y : (L₀).ZMap U (Q₀) (0+1))
    (h : cls ((L₀).hom U (Q₀)) (0+1) x=cls ((L₀).hom U (Q₀)) (0+1) y) :
    Table.degreeZero (literalSuspendRightCycle31 φ U Q 0 x) =
      Table.degreeZero (literalSuspendRightCycle31 φ U Q 0 y) := by
  let D := (L₀).hom U (Q₀)
  let E := (L₀).hom U (Q₁)
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=(0:ℤ)) (x.val-y.val)).mp
    ((cls_eq x y).mp h)
  have h' : ∃ v : E.X (-1), E.d (-1) v =
      (literalSuspendRightCycle31 φ U Q 0 x).val - (literalSuspendRightCycle31 φ U Q 0 y).val := by
    refine ⟨-(literalSuspendRightValue31 φ U Q (-1) w),?_⟩
    rw [map_neg,literalSuspendRightValue_d31 φ U Q (-1),neg_neg]
    change literalSuspendRightValue31 φ U Q 0 (D.d 0 w) =
      literalSuspendRightValue31 φ U Q 0 x.val - literalSuspendRightValue31 φ U Q 0 y.val
    rw [hw,literalSuspendRightValue_sub31]
  exact (cls_eq _ _).mpr ((DiagonalEnriched.boundary_at (D:=E) (n:=(-1:ℤ)) _).mpr h')

#print axioms literalSuspendRightClassCongr31
end HigherReconstruction.PointRecovery.Morita.Z2
end
