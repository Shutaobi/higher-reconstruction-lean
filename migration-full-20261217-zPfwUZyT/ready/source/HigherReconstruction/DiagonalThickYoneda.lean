import HigherReconstruction.DiagonalProbeTransfer
import HigherReconstruction.DiagonalProbeEvaluation

/-!
# Proof of the thick-generator dg Yoneda comparison

The strict formula g ↦ η(x ∘ g) is a quasi-isomorphism on every
generated source. In fact injectivity of the chosen dg resolution is
unnecessary for this individual step.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
variable (Y : Probe A p)

open FiniteProbe

theorem comparison_on_Y (M : ModuleR (source A p)) {J : ModuleR (alg Y)}
    (η : Natural (restrict Y M) J) (h : Quasi (η.atObj ())) :
    Quasi ((comparison Y M η).atObj Y) := by
  let B : Unit → Probe A p := fun _ => Y
  have he : Quasi (atIdentity B () J) := ev_quasi B () J
  apply he.cancel
  refine h.congr ?_
  intro n x
  exact (congrArg ((η.atObj ()).app n) (M.unital Y n x)).symm

theorem yoneda_generated (U : Probe A p) (M : ModuleR (source A p))
    {J : ModuleR (alg Y)} (η : Natural (restrict Y M) J)
    (h : Quasi (η.atObj ())) (g : Generated (rep Y.obj) (rep U.obj)) :
    Quasi (yoneda Y U M η) :=
  generated_quasi Y U g (comparison Y M η) (comparison_on_Y Y M η h)

theorem thickYoneda : ThickYoneda Y :=
  fun U V R g => yoneda_generated Y U (rep V.obj) R.unit (R.iso ()) g

#print axioms comparison_on_Y
#print axioms yoneda_generated
#print axioms thickYoneda
#check thickYoneda
end
end HigherReconstruction.DiagonalEnriched
