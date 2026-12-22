import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaPerfUniqueness31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeFirst31

/-! The original descended Θ reaches every actual SY object on its
original label. It is thus enough to prove full and faithful on this
specific descended functor. This object result does not invoke the
external Corollary 9.3 comparison or infer anything about its Hom maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "CW" => actualCW73FirstDerivedHomInvariant31 (R:=R) k

theorem nativeThetaHZero_afterPerf_obj_surj31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    Function.Surjective (nativeThetaHZeroAfterPerf31 k hCW).obj := by
  rintro ⟨A⟩
  refine ⟨(qAc R ⋙ qPerf31 R).obj A,?_⟩
  exact congrArg (fun G : BoundedCoh R ⥤ ActualSYHZeroObj31 k R => G.obj A)
    (nativeThetaHZero_afterPerf_fac31 k hCW)

theorem nativeThetaHZero_afterPerf_essSurj31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (nativeThetaHZeroAfterPerf31 k hCW).EssSurj where
  mem_essImage Y := by
    obtain ⟨X,e⟩ := nativeThetaHZero_afterPerf_obj_surj31 k hCW Y
    exact ⟨X,⟨eqToIso e⟩⟩

theorem nativeThetaHZero_afterPerf_actualEssSurj31 :
    (nativeThetaHZeroAfterPerf31 k CW).EssSurj :=
  nativeThetaHZero_afterPerf_essSurj31 k CW

#print axioms nativeThetaHZero_afterPerf_obj_surj31
#print axioms nativeThetaHZero_afterPerf_actualEssSurj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
