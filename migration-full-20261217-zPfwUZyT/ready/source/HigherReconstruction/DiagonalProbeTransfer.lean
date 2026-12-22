import HigherReconstruction.DiagonalFiniteDetection

/-!
# A transformation of arbitrary probe modules is a quasi-isomorphism
on every generated object as soon as it is one on the generator

This uses actual enriched naturality. It is neither a triangulated
functor assumption on those modules nor a quasi-isomorphism assumed
for a later comparison.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
variable (Y : Probe A p)

open FiniteProbe
variable (U : Probe A p) {M N : ModuleR (source A p)}

def pair : Bool → Probe A p
  | false => Y
  | true => U

theorem generated_acyclic (g : Generated (rep Y.obj) (rep U.obj))
    (h : Acyclic (M.c Y)) : Acyclic (M.c U) := by
  have base := (obj_orthogonal (pair Y U) false).presented
  have gen := cut_generated (pair Y U) g
  have pres := base.generated gen
  exact detect_acyclic (pair Y U) true false pres (cut (pair Y U) M) h

theorem generated_quasi (g : Generated (rep Y.obj) (rep U.obj))
    (f : Natural M N) (h : Quasi (f.atObj Y)) : Quasi (f.atObj U) :=
  quasi_of_acyclic _ (generated_acyclic Y U (M:=coneOf f) g (acyclic_cone _ h))

#print axioms generated_acyclic
#print axioms generated_quasi
end
end HigherReconstruction.DiagonalEnriched
