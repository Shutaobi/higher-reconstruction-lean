import HigherReconstruction.PaperJoins.Sec085OriginalStalkLiteralAtMaskedProjection
import HigherReconstruction.PaperJoins.Sec085ActualSYNativeSESFixedArrows

/-! Separate the definitional presentation of the *already proved* real
SY short-exact triangle from the transport of its two fixed arrows.
The transport below is plain congruence of a ternary relation. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita HigherReconstruction.Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre SYStalk.OmegaCup31
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8300
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (S : BRTV.Singularity k R) (N T U : BRTV.Coh R)
  (i : N.M →ₗ[R] T.M) (p : T.M →ₗ[R] U.M)

/-- Hom grading and the two arrow values all use this very S. -/
abbrev NativeProjectionSESAtTheseTwoMaps85 : Prop :=
  ∃ d : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule U) (S.coh.atModule N),
    (actualNativeTableOldWorld85 S.model.dg).G.Triangle
      (actualNativeTestPeriodicGrade31 S.model.dg (S.coh.atModule N) (S.coh.atModule T) 0
        (S.coh.fromMap (M:=N) (N:=T) i)).val
      (actualNativeTestPeriodicGrade31 S.model.dg (S.coh.atModule T) (S.coh.atModule U) 0
        (S.coh.fromMap (M:=T) (N:=U) p)).val d

theorem actualTriangleOfTheseTwoLiteralReadings85
    {z : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule N) (S.coh.atModule T)}
    {w : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule T) (S.coh.atModule U)}
    (hz : OriginalStalkIsLiteralAtProjection85 S N T i z)
    (hw : OriginalStalkIsLiteralAtProjection85 S T U p w)
    (h : NativeProjectionSESAtTheseTwoMaps85 S N T U i p) :
    ∃ d : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule U) (S.coh.atModule N),
      (actualNativeTableOldWorld85 S.model.dg).G.Triangle z w d := by
  obtain ⟨d,t⟩ := h
  exact ⟨d,Eq.mpr (congrArg₂ (fun
      (a : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule N) (S.coh.atModule T))
      (b : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule T) (S.coh.atModule U)) =>
        (actualNativeTableOldWorld85 S.model.dg).G.Triangle a b d) hz hw) t⟩

section Native
attribute [local irreducible] actualSYTable31
/-- The original native theorem takes object(N), object(T), object(U),
which are definitionally the stalks of the true reference projection.
Pin every coherent module, rather than asking Lean to reconstruct a
bundle by inverting its underlying-type projection. -/
theorem actualNativeSESOnOriginalProjectionClasses85
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hk : ∀ x, p x = 0 ↔ ∃ y, i y = x) :
    NativeProjectionSESAtTheseTwoMaps85 (actualSYReferenceSingularity31 k (R:=R)) N T U i p :=
  actualSYNativeStalkSESFixedArrows85 k (A:=N) (B:=T) (C:=U) i p hi hp hk
end Native

#print axioms actualTriangleOfTheseTwoLiteralReadings85
#print axioms actualNativeSESOnOriginalProjectionClasses85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
