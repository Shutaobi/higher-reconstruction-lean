import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetOrlov31

/-! Keep the exact named comparison inputs on an abstract fibre.
Applications at a frozen normalized chart do not re-elaborate the
dependent all-K hK binder through that chart's coordinate record. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}

structure ConstructedProjectiveQuartetInputs31 (s : Fibre k R F) where
  Q : NativeAllKoszulPerfectFree31 s
  drinfeld : Table.Drinfeld34PublishedLiteralPretriangulated31 k
  lifting : NativeBoundedProjectiveLiftStacks0649_31 R
  allPerfect : NativeAllKoszulPublishedVerdier31 s Q
  cw : CW93PublishedFiniteStatement31 k R
  d : ℕ
  cardEq : Fintype.card I = d+1
  cover : SecondDerivedMCMStalkCover31 R d
  onto : SecondDerivedEntryCokMapsOnto31 k s

namespace ConstructedProjectiveQuartetInputs31
variable {s : Fibre k R F} (P₀ : ConstructedProjectiveQuartetInputs31 s)

def orlov31 (a : Affine F) : Orlov s (actualSYReferenceSingularity31 k (R:=R)) (ordinary F) :=
  actualConstructedProjectiveOrlov31
    s P₀.Q a P₀.drinfeld P₀.lifting P₀.allPerfect P₀.cw P₀.d P₀.cardEq P₀.cover P₀.onto

theorem entry31 (a : Affine F) : (P₀.orlov31 a).Entry :=
  actualConstructedProjectiveOrlov_entry31
    s P₀.Q a P₀.drinfeld P₀.lifting P₀.allPerfect P₀.cw P₀.d P₀.cardEq P₀.cover P₀.onto

#print axioms ConstructedProjectiveQuartetInputs31
#print axioms orlov31
#print axioms entry31
end ConstructedProjectiveQuartetInputs31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
