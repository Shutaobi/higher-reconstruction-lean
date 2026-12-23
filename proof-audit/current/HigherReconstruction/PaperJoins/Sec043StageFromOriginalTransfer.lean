import HigherReconstruction.PaperJoins.Sec043OriginalFixedRelative
import HigherReconstruction.HHCOSTaggedLifting

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase

universe u
variable {k : Type u} [Field k]
variable (X : Negative k) [Nontrivial X.D.T]
  {I : Type u} {E : Model k I (X.Trunc 0)}
  (t : Transition E (originalWordModel X)) (m : ∀ i, E.m [i] = 0)
  (qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap)))
  (d : ℤ)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite (X.Trunc 0)
    ((quotientPresents X (HomBasis.choose X.D)).Graded i))
  (above : Intrinsic.Above (originalDGSide X) d)

/-- No new minimal model, choice of H⁰ coordinates, or central base.
The left finiteness assumption is on the original quotient presentation. -/
def stageFromOriginalTransfer43 : StageData (R := X.Trunc 0) (originalDGSide X) d where
  A := I
  M := E
  t := t
  qi := qi
  m := m
  coords := originalCoordinates X t m qi
  fg := fun i hi => fg i hi
  above := above

/-- The old source envelope is admissible literally, with no isomorphism of models. -/
example (h : HasEnvelope E m) :
    HasEnvelope (stageFromOriginalTransfer43 X t m qi d fg above).M
      (stageFromOriginalTransfer43 X t m qi d fg above).m := h

#print axioms stageFromOriginalTransfer43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
