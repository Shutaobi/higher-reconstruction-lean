import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalSelectedTwIntrinsic

/-! At the common padded quotient, the field and ring-only data of
the two original quartets need be supplied only once. The other
presentation still requires its own all-bounded K comparison and
literal Coker map lifting. Do not change the right presentation by
conjugating an unrelated comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31

open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31

universe u
variable {k I J R : Type u} [Field k] [Fintype I] [Fintype J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}

/-- Copy just the fields on exactly the same R and d. -/
def rightOnSameRingAndRank21 (p : ConstructedProjectiveQuartetInputs31 s)
    (hcard : Fintype.card J = Fintype.card I)
    (Q : NativeAllKoszulPerfectFree31 t) (hK : NativeAllKoszulPublishedVerdier31 t Q)
    (hOn : SecondDerivedEntryCokMapsOnto31 k t) :
    ConstructedProjectiveQuartetInputs31 t where
  Q := Q
  drinfeld := p.drinfeld
  lifting := p.lifting
  allPerfect := hK
  cw := p.cw
  d := p.d
  cardEq := hcard.trans p.cardEq
  cover := p.cover
  onto := hOn

#print axioms rightOnSameRingAndRank21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31

namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open FormalDiagonalHessian PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic BRTV.Fibre BRTV.SYStalk.OmegaCup31

variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) {m n : ℕ}
  [IsLocalRing (rings E.F m)]

/-- Read the right quartet at exactly the given stable ring isomorphism.
The equality of padded variable counts is that of the original
Equation.ring_balance, hence requires no second rank or depth input. -/
def canonicalRightPaddedQuartetOfSameRing21
    (e : rings E.F m ≃ₐ[k] rings F.F n)
    (pL : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate E.F m) (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m)))
    (Q : NativeAllKoszulPerfectFree31 (Fibre.ofEquiv (F := iterate F.F n) e))
    (hK : NativeAllKoszulPublishedVerdier31 (Fibre.ofEquiv (F := iterate F.F n) e) Q)
    (hOn : SecondDerivedEntryCokMapsOnto31 k (Fibre.ofEquiv (F := iterate F.F n) e)) :
    ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv (F := iterate F.F n) e) := by
  have hcard : Fintype.card (Extra J n) = Fintype.card (Extra I m) := by
    rw [extra_card,extra_card]
    exact (E.ring_balance F e).symm
  exact pL.rightOnSameRingAndRank21 hcard Q hK hOn

#print axioms canonicalRightPaddedQuartetOfSameRing21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
