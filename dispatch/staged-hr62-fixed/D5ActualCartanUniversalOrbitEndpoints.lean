import D5ActualCartanUniversalPositiveOrbit
import Mathlib.Tactic.FinCases

/-! Evaluate the same actual Cartan orbit at 0 and 1. The endpoint
at 1 is the original ring map, and the endpoint at 0 is characterized
by all its original roots/coordinates and its unchanged ground map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]

theorem actualCartanUniversalPoint_ext {f g : ActualCartanUniversalRing K →+* A}
    (hground : actualCartanUniversalPointGround f = actualCartanUniversalPointGround g)
    (hroots : actualCartanUniversalPointRoots f = actualCartanUniversalPointRoots g)
    (hfibre : actualCartanUniversalPointFibre f = actualCartanUniversalPointFibre g) :
    f = g := by
  have h : f.comp (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)) =
      g.comp (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)) := by
    rw [← actualCartanUniversalPointCoordinateEval_matches f, ← actualCartanUniversalPointCoordinateEval_matches g,
      hground, hroots, hfibre]
  apply RingHom.ext
  intro a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun h z

variable (f : ActualCartanUniversalRing K →+* A)

def actualCartanUniversalOrbitValue (s : A) : ActualCartanUniversalRing K →+* A :=
  (Polynomial.evalRingHom s).comp (actualCartanUniversalPositiveOrbit f)

theorem actualCartanUniversalOrbitValue_read_ground (s : A) :
    actualCartanUniversalPointGround (actualCartanUniversalOrbitValue f s) = actualCartanUniversalPointGround f := by
  apply RingHom.ext
  intro a
  change Polynomial.evalRingHom s
      (actualCartanUniversalPositiveOrbit f (actualCartanUniversalScalar (MvPolynomial.C a))) = _
  rw [actualCartanUniversalPositiveOrbit_read_ground]
  exact Polynomial.eval_C

theorem actualCartanUniversalOrbitValue_read_root (s : A) (j : Index) :
    actualCartanUniversalPointRoots (actualCartanUniversalOrbitValue f s) j =
      s * actualCartanUniversalPointRoots f j := by
  change Polynomial.evalRingHom s
      (actualCartanUniversalPositiveOrbit f (actualCartanUniversalScalar (actualCartanUniversalRoot K j))) = _
  rw [actualCartanUniversalPositiveOrbit_read_root, map_mul]
  simp

theorem actualCartanUniversalOrbitValue_read_fibre (s : A) (j : Fin 3) :
    actualCartanUniversalPointFibre (actualCartanUniversalOrbitValue f s) j =
      s ^ actualD5CartanFibreWeight j * actualCartanUniversalPointFibre f j := by
  change Polynomial.evalRingHom s
      (actualCartanUniversalPositiveOrbit f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j))) = _
  rw [actualCartanUniversalPositiveOrbit_read_fibre, map_mul, map_pow]
  simp

theorem actualCartanUniversalOrbitValue_one : actualCartanUniversalOrbitValue f 1 = f := by
  apply actualCartanUniversalPoint_ext (actualCartanUniversalOrbitValue_read_ground f 1)
  · funext j
    rw [actualCartanUniversalOrbitValue_read_root, one_mul]
  · funext j
    rw [actualCartanUniversalOrbitValue_read_fibre, one_pow, one_mul]

theorem actualCartanUniversalOrbitValue_zero_roots :
    actualCartanUniversalPointRoots (actualCartanUniversalOrbitValue f 0) = (fun _ => 0) := by
  funext j
  rw [actualCartanUniversalOrbitValue_read_root, zero_mul]

theorem actualCartanUniversalOrbitValue_zero_fibre :
    actualCartanUniversalPointFibre (actualCartanUniversalOrbitValue f 0) = (fun _ => 0) := by
  funext j
  have h : actualD5CartanFibreWeight j ≠ 0 := by fin_cases j <;> decide
  rw [actualCartanUniversalOrbitValue_read_fibre, zero_pow h, zero_mul]

theorem actualCartanUniversalOrbitValue_zero_unique
    (g : ActualCartanUniversalRing K →+* A)
    (hground : actualCartanUniversalPointGround f = actualCartanUniversalPointGround g) :
    actualCartanUniversalOrbitValue f 0 = actualCartanUniversalOrbitValue g 0 :=
  actualCartanUniversalPoint_ext
    ((actualCartanUniversalOrbitValue_read_ground f 0).trans
      (hground.trans (actualCartanUniversalOrbitValue_read_ground g 0).symm))
    ((actualCartanUniversalOrbitValue_zero_roots f).trans (actualCartanUniversalOrbitValue_zero_roots g).symm)
    ((actualCartanUniversalOrbitValue_zero_fibre f).trans (actualCartanUniversalOrbitValue_zero_fibre g).symm)

#print axioms actualCartanUniversalPoint_ext
#print axioms actualCartanUniversalOrbitValue_one
#print axioms actualCartanUniversalOrbitValue_zero_unique
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
