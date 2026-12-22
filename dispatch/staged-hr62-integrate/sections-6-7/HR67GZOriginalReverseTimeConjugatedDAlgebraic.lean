import HigherReconstruction.HR67GZOriginalReverseTimeParityAtoms

/-! The algebraic part of conjugating the same coefficient
differential by the original reverse/time sign involution. Continuity
for the conjugate is separate; no second Raw model is chosen. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical

universe u
variable {k I J : Type u} [Field k]
    (q : GradedQuiver I J) (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Sq" => (originalReverseTimeParity (k:=k) q)
local notation "Aq" => ((PCDual.GZ.gamma q).Path → k)

def originalReverseTimeConjugatedD : Module.End k Aq :=
  Sq.comp (E.d.comp Sq)

theorem originalReverseTimeConjugatedD_apply (x : Aq) :
    originalReverseTimeConjugatedD q E x = Sq (E.d (Sq x)) := rfl

theorem originalReverseTimeConjugatedD_square (x : Aq) :
    originalReverseTimeConjugatedD q E (originalReverseTimeConjugatedD q E x) = 0 := by
  change Sq (E.d (Sq (Sq (E.d (Sq x))))) = 0
  rw [originalReverseTimeParity_involutive (k:=k) q (E.d (Sq x)), E.sq, map_zero]

theorem originalReverseTimeConjugatedD_grade :
    Grade (originalReverseTimeConjugatedD q E) := by
  intro n x hx
  have hS := originalReverseTimeParity_homogeneous q n x hx
  exact originalReverseTimeParity_homogeneous q (n + 1) (E.d (Sq x))
    (E.grade n (Sq x) hS)

theorem originalReverseTimeConjugatedD_leibniz (x y : Aq) :
    originalReverseTimeConjugatedD q E (prod x y) =
      prod (originalReverseTimeConjugatedD q E x) y +
        prod (signed x) (originalReverseTimeConjugatedD q E y) := by
  let S : Module.End k Aq := Sq
  change S (E.d (S (prod x y))) = prod (S (E.d (S x))) y + prod (signed x) (S (E.d (S y)))
  have hm (u v : Aq) : S (prod u v) = prod (S u) (S v) :=
    originalReverseTimeParity_prod q u v
  have hy : S (S y) = y := originalReverseTimeParity_involutive (k:=k) q y
  have hx : S (S x) = x := originalReverseTimeParity_involutive (k:=k) q x
  have hsign : S (signed (S x)) = signed x :=
    (originalReverseTimeParity_signed q (S x)).trans
      (congrArg (signed (q:=PCDual.GZ.gamma q)) hx)
  calc
    _ = S (E.d (prod (S x) (S y))) := congrArg (fun z : Aq => S (E.d z)) (hm x y)
    _ = S (prod (E.d (S x)) (S y) + prod (signed (S x)) (E.d (S y))) :=
      congrArg (fun z : Aq => S z) (E.leibniz (S x) (S y))
    _ = _ := by
      rw [map_add, hm (E.d (S x)) (S y), hm (signed (S x)) (E.d (S y)), hy, hsign]

#print axioms originalReverseTimeConjugatedD_square
#print axioms originalReverseTimeConjugatedD_grade
#print axioms originalReverseTimeConjugatedD_leibniz
end HigherReconstruction.PCDual.GZ.Literal
end
