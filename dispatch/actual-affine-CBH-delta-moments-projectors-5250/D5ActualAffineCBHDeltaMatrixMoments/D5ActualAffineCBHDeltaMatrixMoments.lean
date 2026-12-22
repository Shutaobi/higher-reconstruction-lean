import HigherReconstruction.GKExtended
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A division-free delta-dimensional representation of the actual
six-vertex doubled graph. These are matrix identities over the
parameter ring itself and use the trace relation only at the last leaf. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.DeltaMatrices
open Edge
universe u
variable (R : Type u) [CommRing R]

abbrev Mat := Matrix (Fin 8) (Fin 8) R

def E (v : Option V) : Mat R :=
  match v with
  | none => Matrix.single 0 0 1
  | some j => ![Matrix.single 1 1 1, Matrix.single 2 2 1 + Matrix.single 3 3 1,
      Matrix.single 4 4 1 + Matrix.single 5 5 1, Matrix.single 6 6 1, Matrix.single 7 7 1] j

def U : Mat R := Matrix.single 0 2 1

variable {R}
variable (lam : Option V → R)

def dLeft : R := lam (some 2) + (lam (some 1) + lam none)
def dRight : R := lam (some 2) + (lam (some 1) + lam (some 0))
def pivot : R := dLeft lam + lam (some 3)

def Z : Mat R := Matrix.single 2 0 (lam none) + Matrix.single 3 0 1

def X (a : Edge) : Mat R :=
  match a with
  | u₁ => Matrix.single 1 3 1
  | v₁ => Matrix.single 3 1 (lam (some 0))
  | u₂ => Matrix.single 2 4 1 + Matrix.single 3 5 1
  | v₂ => Matrix.single 4 2 (lam (some 1) + lam none) + Matrix.single 5 2 1 +
      Matrix.single 5 3 (lam (some 1) + lam (some 0))
  | Edge.plus => Matrix.single 4 6 1
  | qplus => Matrix.single 6 4 (-(lam (some 3))) +
      Matrix.single 6 5 (-(pivot lam * dRight lam))
  | Edge.minus => Matrix.single 4 7 (pivot lam) + Matrix.single 5 7 1
  | qminus => Matrix.single 7 4 1 + Matrix.single 7 5 (dRight lam)

private theorem single_neg (i j : Fin 8) (a : R) :
    Matrix.single i j (-a) = -Matrix.single i j a :=
  map_neg (Matrix.singleAddMonoidHom i j) a

theorem extra : U R * Z lam = lam none • E R none := by
  simp (config := {decide := true}) [U, Z, E, mul_add]

theorem first : X lam u₁ * X lam v₁ = lam (some 0) • E R (some 0) := by
  simp [X, E]

theorem second : X lam u₂ * X lam v₂ - X lam v₁ * X lam u₁ - Z lam * U R =
    lam (some 1) • E R (some 1) := by
  simp (config := {decide := true}) [X, E, Z, U, mul_add, add_mul, smul_add,
    Matrix.single_add, sub_eq_add_neg]
  abel

theorem fork : X lam Edge.plus * X lam qplus + X lam Edge.minus * X lam qminus -
    X lam v₂ * X lam u₂ = lam (some 2) • E R (some 2) := by
  simp (config := {decide := true}) [X, E, dLeft, dRight, pivot, mul_add, add_mul,
    smul_add, Matrix.single_add, single_neg, sub_eq_add_neg]
  abel

theorem pos : X lam qplus * X lam Edge.plus = -(lam (some 3)) • E R (some 3) := by
  simp (config := {decide := true}) [X, E, add_mul]
  exact single_neg 6 6 _

def weightedTrace : R :=
  lam none + lam (some 0) + 2 * lam (some 1) + 2 * lam (some 2) + lam (some 3) + lam (some 4)

theorem neg (htrace : weightedTrace lam = 0) :
    X lam qminus * X lam Edge.minus = -(lam (some 4)) • E R (some 4) := by
  have h : pivot lam + dRight lam = -(lam (some 4)) := by
    calc
      _ = weightedTrace lam - lam (some 4) := by unfold pivot dLeft dRight weightedTrace; ring
      _ = _ := by rw [htrace, zero_sub]
  simp (config := {decide := true}) [X, E, mul_add, add_mul, ← Matrix.single_add, h]
  exact single_neg 7 7 _

#print axioms extra
#print axioms first
#print axioms second
#print axioms fork
#print axioms pos
#print axioms neg
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.DeltaMatrices
