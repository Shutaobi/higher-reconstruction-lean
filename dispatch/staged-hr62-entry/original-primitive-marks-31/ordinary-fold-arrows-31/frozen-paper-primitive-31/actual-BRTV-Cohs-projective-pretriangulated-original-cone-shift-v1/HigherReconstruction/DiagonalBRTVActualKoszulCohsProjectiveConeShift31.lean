import HigherReconstruction.DiagonalBRTVActualKoszulFoldQuasiTotalInverse31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictProjectiveCategory31

/-! The very same actual K cone and signed integral shift preserve the bounded termwise-projective affine Cohs objects. The projective quasi criterion is exactly the acyclicity of this native cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

open DiagonalEnriched (Acyclic)

def actualKoszulCohsProjectiveShift31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    actualKoszulFiniteProjectiveObj31 F :=
  ⟨A.val.nativeKoszulShift31 n,fun i => A.property (i+n)⟩

def actualKoszulCohsProjectiveCone31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    actualKoszulFiniteProjectiveObj31 F :=
  ⟨nativeKoszulCone31 (show A.val ⟶ B.val from f),
    foldNativeConeIsProjective31 (show A.val ⟶ B.val from f) A.property B.property⟩

theorem actualKoszulCohsProjectiveCone_acyclic_iff31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    Acyclic (actualKoszulCohsProjectiveCone31 f).val.base.cochain ↔ actualKoszulCohsProjectiveQuasi31 F f := by
  let g : A.val ⟶ B.val := f
  change Acyclic (chainCone31 (show A.val.base ⟶ B.val.base from g.val)).cochain ↔ quasi31 F g
  exact chainCone31_acyclic_iff g.val

#print axioms actualKoszulCohsProjectiveShift31
#print axioms actualKoszulCohsProjectiveCone31
#print axioms actualKoszulCohsProjectiveCone_acyclic_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
