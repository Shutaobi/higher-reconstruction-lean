import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowLift31
import HigherReconstruction.DiagonalBRTVActualKoszulConeSquare31

/-! The same resolved arrow has a finite projective strict cone. Its
actual cone-square quasi identifies precisely that cone with the original
unresolved strict K cone in the native first category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)

def nativeKoszulProjectiveArrowCone31 : actualKoszulFiniteProjectiveObj31 F :=
  ⟨nativeKoszulCone31 r.arrow,fun i => by
    letI : Module.Projective (P k I) (r.right.val.base.cochain.X i) := r.right.property i
    letI : Module.Projective (P k I) (r.left.val.base.cochain.X (i+1)) := r.left.property (i+1)
    change Module.Projective (P k I) (r.right.val.base.cochain.X i × r.left.val.base.cochain.X (i+1))
    infer_instance⟩

def nativeKoszulProjectiveArrowConeDerivedIso31 :
    (q31 F).obj (nativeKoszulProjectiveArrowCone31 r).val ≅ (q31 F).obj (nativeKoszulCone31 f) := by
  let w := nativeKoszulConeSquare31 r.arrow f r.p r.q r.square
  letI : IsIso ((q31 F).map w) :=
    q31_inverts w (nativeKoszulConeSquare_quasi31 r.arrow f r.p r.q r.square r.quasiP r.quasiQ)
  exact asIso ((q31 F).map w)

#print axioms nativeKoszulProjectiveArrowCone31
#print axioms nativeKoszulProjectiveArrowConeDerivedIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
