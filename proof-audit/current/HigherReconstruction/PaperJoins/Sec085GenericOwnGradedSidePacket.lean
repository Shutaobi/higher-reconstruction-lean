import HigherReconstruction.D5GeoGradedPair

/-! Type the existing marked graded pair by its two already chosen
one-side Booth/period/label packets. The endpoint predicate is the
exact graded Pair with the prescribed original canonical mark, not a
weaker unlabelled graded isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.PeriodFold
open HHPrimitive.COS HigherReconstruction.Periodic HigherReconstruction.HHBarMap.DGSide
universe u
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

structure OwnGradedSide85 (K : Type u) [Field K] where
  A : AlgebraDG K
  L : AlgebraDG K
  R : Type u
  [ring : Ring R]
  [alg : Algebra K R]
  booth : Booth A L
  period : Period L
  label : Mark L R
  canon : Mark A R

attribute [instance] OwnGradedSide85.ring OwnGradedSide85.alg

namespace OwnGradedSide85
variable {K : Type u} [Field K] {A L : AlgebraDG K}
variable {R : Type u} [Ring R] [Algebra K R]

def ofData (b : Booth A L) (p : Period L) (m : Mark L R) (a : Mark A R) :
    OwnGradedSide85 K where
  A := A
  L := L
  R := R
  ring := inferInstance
  alg := inferInstance
  booth := b
  period := p
  label := m
  canon := a

variable (X Y : OwnGradedSide85 K)

def pairOutcome85 (φ : X.R ≃ₐ[K] Y.R) : Prop :=
  ∃ g : Pair X.booth Y.booth X.period Y.period X.label Y.label φ,
    ∀ v, Y.canon.label (g.base.g 0 v) = φ (X.canon.label v)

end OwnGradedSide85
#print axioms OwnGradedSide85.ofData
#print axioms OwnGradedSide85.pairOutcome85
end HigherReconstruction.D5Contact.Formal.Geometry.PeriodFold
end
