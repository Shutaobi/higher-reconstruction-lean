import HigherReconstruction.PeifferNodeMaps
import HigherReconstruction.PeifferNodeIdeal
import HigherReconstruction.PeifferNodePush

/-! The original two-labelled blow-up centre before completion
extends to the same centre (u,w) of the original formal node.
This does not construct a Rees scheme or assert any global sections. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private theorem nodeMapSpanPair31 {D R : Type*} [CommRing D] [CommRing R]
    (p : D →+* R) (x y : D) (u w : R) (hx : p x = u) (hy : p y = w) :
    Ideal.map p (Ideal.span ({x, y} : Set D)) = Ideal.span ({u, w} : Set R) := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hx, hy]

variable (k : Type u) [Field k]

def literalOriginalReesCentre31 : Ideal (cone k) :=
  Ideal.span ({cU k, cW k} : Set (cone k))

/-- The exact old cU,cW map to the labelled original u,w in this
order, for the degree-one labels of the two charts. -/
theorem literalOriginalReesCentreOrderedRead31 :
    ((baseEval (reflection k) (formalS k)).toRingHom (cU k),
      (baseEval (reflection k) (formalS k)).toRingHom (cW k)) =
      ((reflection k).u, (reflection k).w) :=
  Prod.ext (evalU (reflection k) (formalS k)) (evalW (reflection k) (formalS k))

theorem literalOriginalReesCentreBaseChange31 :
    (literalOriginalReesCentre31 k).map (baseEval (reflection k) (formalS k)).toRingHom =
      (reflection k).I :=
  nodeMapSpanPair31 (baseEval (reflection k) (formalS k)).toRingHom
    (cU k) (cW k) (reflection k).u (reflection k).w
    (evalU (reflection k) (formalS k)) (evalW (reflection k) (formalS k))

#print axioms literalOriginalReesCentreOrderedRead31
#print axioms literalOriginalReesCentreBaseChange31
end HigherReconstruction.ResidueDual.Node.Cech
end
