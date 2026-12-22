import HigherReconstruction.D5GeoCompletedChartOrientation
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-! Independent ordinary affine D₅ path presentation, in the original
Extended traversal convention. This is the algebraic word quotient
and has no semigroup-completion or surface-ring parameter. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open Edge

universe u
variable (R : Type u) [CommRing R]

abbrev Free := FreeAlgebra R Extended.Letter

def pathVertex (i : Option V) : Free R := FreeAlgebra.ι R (.point i)
def pathArrow (a : Edge) : Free R := FreeAlgebra.ι R (.arrow a)
def pathOut : Free R := FreeAlgebra.ι R .out
def pathBack : Free R := FreeAlgebra.ι R .back

variable {R}

inductive Relation (lam : Option V → R) : Free R → Free R → Prop
  | ortho (i j : Option V) : Relation lam (pathVertex R i * pathVertex R j)
      (if i = j then pathVertex R i else 0)
  | vertexUnit : Relation lam
      (pathVertex R none + (pathVertex R (some 0) + pathVertex R (some 1) +
        pathVertex R (some 2) + pathVertex R (some 3) + pathVertex R (some 4))) 1
  | source (a : Edge) : Relation lam (pathVertex R (some (src a)) * pathArrow R a) (pathArrow R a)
  | target (a : Edge) : Relation lam (pathArrow R a * pathVertex R (some (src (rev a)))) (pathArrow R a)
  | sourceOut : Relation lam (pathVertex R none * pathOut R) (pathOut R)
  | targetOut : Relation lam (pathOut R * pathVertex R (some 1)) (pathOut R)
  | sourceBack : Relation lam (pathVertex R (some 1) * pathBack R) (pathBack R)
  | targetBack : Relation lam (pathBack R * pathVertex R none) (pathBack R)
  | extra : Relation lam (pathOut R * pathBack R) (lam none • pathVertex R none)
  | first : Relation lam (pathArrow R u₁ * pathArrow R v₁) (lam (some 0) • pathVertex R (some 0))
  | second : Relation lam
      (pathArrow R u₂ * pathArrow R v₂ - pathArrow R v₁ * pathArrow R u₁ - pathBack R * pathOut R)
      (lam (some 1) • pathVertex R (some 1))
  | fork : Relation lam
      (pathArrow R Edge.plus * pathArrow R qplus + pathArrow R Edge.minus * pathArrow R qminus -
        pathArrow R v₂ * pathArrow R u₂)
      (lam (some 2) • pathVertex R (some 2))
  | pos : Relation lam (pathArrow R qplus * pathArrow R Edge.plus) (-(lam (some 3)) • pathVertex R (some 3))
  | neg : Relation lam (pathArrow R qminus * pathArrow R Edge.minus) (-(lam (some 4)) • pathVertex R (some 4))

variable (lam : Option V → R)

abbrev Pi := RingQuot (Relation lam)

def q : Free R →ₐ[R] Pi lam := RingQuot.mkAlgHom R (Relation lam)
def e (i : Option V) : Pi lam := q lam (pathVertex R i)
def X (a : Edge) : Pi lam := q lam (pathArrow R a)
def U : Pi lam := q lam (pathOut R)
def Z : Pi lam := q lam (pathBack R)

theorem q_rel {x y : Free R} (h : Relation lam x y) : q lam x = q lam y :=
  RingQuot.mkAlgHom_rel R h

theorem q_surjective : Function.Surjective (q lam) :=
  RingQuot.mkAlgHom_surjective R (Relation lam)

theorem e_mul (i j : Option V) : e lam i * e lam j = if i = j then e lam i else 0 := by
  by_cases h : i = j
  · simpa only [e, if_pos h, map_mul] using q_rel lam (Relation.ortho i j)
  · simpa only [e, if_neg h, map_mul, map_zero] using q_rel lam (Relation.ortho i j)

theorem e_none_idempotent : e lam none * e lam none = e lam none := by
  rw [e_mul, if_pos rfl]

theorem e_sum_one :
    e lam none + (e lam (some 0) + e lam (some 1) + e lam (some 2) + e lam (some 3) + e lam (some 4)) = 1 := by
  simpa only [e, map_add, map_one] using q_rel lam Relation.vertexUnit

theorem U_mul_Z : U lam * Z lam = lam none • e lam none := by
  simpa only [U, Z, e, map_mul, map_smul] using q_rel lam Relation.extra

#print axioms q_rel
#print axioms q_surjective
#print axioms e_mul
#print axioms e_none_idempotent
#print axioms e_sum_one
#print axioms U_mul_Z
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
