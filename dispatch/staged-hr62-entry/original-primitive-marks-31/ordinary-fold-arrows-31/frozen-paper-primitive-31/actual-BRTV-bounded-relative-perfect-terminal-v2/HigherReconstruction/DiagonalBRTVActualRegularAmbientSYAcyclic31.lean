import HigherReconstruction.DiagonalBRTVActualAmbientCartierBounds31
import HigherReconstruction.DiagonalBRTVNativeBoundedDiskResolution31
import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31
import HigherReconstruction.DiagonalBRTVTableConeInvertibleFromEpsilon31

/-! The actual ambient regular-ring singular dg table is Hom-acyclic
in every degree. The contraction is the literal perfect epsilon on
each original bounded ambient label, not an identification with an
arbitrarily chosen dg model or an H⁰-only zero test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable (k : Type u) [Field k] {I : Type u} [Fintype I]
variable {F : P k I} (a : Affine F)

include a in
theorem actualRegularAmbientPerfect31 (A : BoundedCoh (P k I)) : nativePerfectK31 (P k I) A := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  have h i : FiniteQuotient.Recognition.Periodic.Bound (P k I) (Fintype.card I)
      (A.cochain.X i) := by
    letI : Module.Finite (P k I) (A.cochain.X i) := A.finiteTerm i
    exact Fibre.brtvRegularAmbientFiniteBound31 a (A.cochain.X i)
  obtain ⟨Q,hQ,f,hf⟩ := nativeBoundedProjectiveResolutionOfTermBound31 (Fintype.card I) A h
  exact nativePerfectK31_of_quasi_from_projective hQ f hf

include a in
theorem actualRegularAmbientSYHomAcyclic31 (A B : BoundedCoh (P k I)) :
    Acyclic ((actualSYTable31 k (R:=P k I)).hom A B) := by
  let C := actualCW73FirstDerivedHomInvariant31 k (R:=P k I)
  let hB := actualRegularAmbientPerfect31 k a B
  let e := actualSYNativePerfectEpsilon31 k C B hB
  exact Table.homAcyclic_of_identityBoundary31 A e
    (actualSYNativePerfectEpsilon_d31 k C B hB)

#print axioms actualRegularAmbientPerfect31
#print axioms actualRegularAmbientSYHomAcyclic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
