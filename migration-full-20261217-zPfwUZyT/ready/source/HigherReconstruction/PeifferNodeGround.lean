import HigherReconstruction.PeifferNodeCert

/-! # Vary the positive-index rings without changing the base at index zero -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k]

/-- Individual input to recognition. The residue field, completeness,
    nonfree corner, and both cohomology modules are intrinsic. -/
structure Ground where
  R : Type u
  [ringR : CommRing R]
  [algR : Algebra k R]
  [locR : IsLocalRing R]
  [domR : IsDomain R]
  [noeR : IsNoetherianRing R]
  [completeR : IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  onto : Function.Surjective (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R))
  G : Type u
  [addG : AddCommGroup G]
  [spaceG : Module k G]
  [moduleG : Module R G]
  [towerG : IsScalarTower k R G]
  [finiteG : Module.Finite R G]
  [nzG : Nontrivial G]
  [nofree : IsEmpty (Corner R G)]
  computed : Computation ((C R G).data k).words

attribute [instance] Ground.ringR Ground.algR Ground.locR Ground.domR Ground.noeR Ground.completeR
  Ground.addG Ground.spaceG Ground.moduleG Ground.towerG Ground.finiteG Ground.nzG Ground.nofree

namespace Ground
variable {k} (N : Ground k) (rest : ℕ → Type u)

abbrev stages : ℕ → Type u
  | 0 => N.R
  | n+1 => rest n

@[reducible] def ringStages [∀ n, CommRing (rest n)] : ∀ n, CommRing (N.stages rest n)
  | 0 => N.ringR
  | n+1 => inferInstanceAs (CommRing (rest n))

attribute [local instance] ringStages
@[reducible] def algStages [∀ n, CommRing (rest n)] [∀ n, Algebra k (rest n)] :
    ∀ n, Algebra k (N.stages rest n)
  | 0 => N.algR
  | n+1 => inferInstanceAs (Algebra k (rest n))

#print axioms ringStages
#print axioms algStages
end Ground
end HigherReconstruction.ResidueDual.Node

