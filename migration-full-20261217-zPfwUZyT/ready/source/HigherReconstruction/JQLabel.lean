import HigherReconstruction.JQMark

/-!
# Genuine zero-class reading on a labelled presentation
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect
  BarConcreteLifting HHBarMap HHArityCone
open HHPrimitive HHPrimitive.COS
universe u
variable {k R I : Type u} [Field k] [Ring R] [Algebra k R]
  {U : Model k I R}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 170000

namespace Bare
variable {Q : Type u} [Ring Q] [Algebra k Q] {X : AlgebraDG k}
   (P : DGSide U Q) (s : Bare U)
   (label : H X 0 ≃ₗ[k] R) (t : Tagged (X:=X) P label)

/-- Read at suspension degree -1, then along the actual labelled edge. -/
def atZero : s.model.zeroLetters ≃ₗ[k] H X 0 :=
  (LinearEquiv.ofBijective
    (COS.classes (COS.taylor P s.transition) s.minimal (-1))
    (COS.classes_bijective P s.transition s.minimal s.unary_bijective (-1))).trans
      (t.edge.equiv 0)

theorem marking (x : s.model.zeroLetters) :
    label (s.atZero P label t x) = s.model.zeroCoordinates x := by
  exact (t.atZero _).trans (COS.project_class P s.transition s.minimal x)

include label t in
theorem coordinates : Function.Bijective s.model.zeroCoordinates := by
  have p : ⇑s.model.zeroCoordinates = ⇑label ∘ ⇑(s.atZero P label t) :=
    funext fun x => (s.marking P label t x).symm
  rw [p]
  exact label.bijective.comp (s.atZero P label t).bijective

def labelled : NCCR.Transfer P where
  J := s.J
  M := s.model
  t := s.transition
  qi := s.unary_bijective
  m := s.minimal
  coords := s.coordinates P label t

#print axioms atZero
#print axioms marking
#print axioms coordinates
#print axioms labelled
end Bare
end HigherReconstruction.PeifferBar.NCCR
