/-! Finite indexed syntax. The retract datum and the actual arrow determining the
standard block are parameters. No representability search is stored. -/
namespace HigherReconstruction.PointRecovery.Morita
universe u v w

inductive FiniteWitnessTree21 {S : Type u} (K : S)
    (R : S → S → Type v) (C : S → S → Type w)
    (endpoint : (X Y : S) → C X Y → S) : S → Type (max u v w)
  | seed : FiniteWitnessTree21 K R C endpoint K
  | retract {X Y : S} (r : R X Y) (child : FiniteWitnessTree21 K R C endpoint Y) :
      FiniteWitnessTree21 K R C endpoint X
  | standardCone {X Y : S} (c : C X Y)
      (left : FiniteWitnessTree21 K R C endpoint X)
      (right : FiniteWitnessTree21 K R C endpoint Y) :
      FiniteWitnessTree21 K R C endpoint (endpoint X Y c)

#print axioms FiniteWitnessTree21
end HigherReconstruction.PointRecovery.Morita
