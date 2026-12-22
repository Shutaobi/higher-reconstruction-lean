import HigherReconstruction.JTDifferential
import HigherReconstruction.JTTransfer

/-!
# The actual first arrow of Theorem ordinary-completed-bridge

The dg map is the universal homomorphism on the ordinary h-adjunction.
On each weight it has been identified with simultaneous completion.
Use acyclicity of the adic cone of §6.1 without assuming a single
additional quasi-isomorphism on completed h-words.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

open Ordinary
open HigherReconstruction.CompletedBarFiniteAdic

namespace Source

def index (X : HigherReconstruction.HAdjoin.Data k Λ) :
    Index (A:=Weight X) (dg X).gr X.down where
  e n := (X.piece n).subtype
  inj n := (X.piece n).subtype_injective
  grade := by
    intro n x
    change x.val ∈ part X (-(n:ℤ))
    rw [negative];exact x.property
  top := fun _ hi _ hx => positive X hi hx
  onto := by
    intro n x hx
    change x ∈ part X (-(n:ℤ)) at hx
    rw [negative] at hx
    exact ⟨⟨x,hx⟩,rfl⟩
  diff _ _ := rfl

end Source

namespace Coeff
variable (c : Coeff I X S) (hc : Function.Bijective (scalar R X))
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 300000

section Complete
variable [IsAdicComplete I Λ]

def finishedIndex : Index S.adjoin.gr (completedD R X I) where
  e := c.pack hc
  inj := c.pack_injective hc
  grade := c.pack_grade hc
  top _ hi _ hx := S.adjoin.negative hi hx
  onto n _ hx := c.pack_onto hc n hx
  diff := c.differential hc

variable [IsNoetherianRing R] [Module.Finite R Λ] [FiniteDimensional k (R ⧸ I)]
  [IsAdicComplete I R]

include hc in
theorem quasi (hI : I ≤ Ideal.jacobson ⊥) : QuasiIso c.dgMap.chain :=
  Index.transfer (Source.index X) (c.finishedIndex hc) (wordMap R X hc I)
    c.dgMap.chain (c.square hc) (wordMap_cone R X hc I hI)
end Complete

variable [IsNoetherianRing R] [Module.Finite R Λ] [FiniteDimensional k (R ⧸ I)]
  [IsAdicComplete I R]

def arrow (c : Coeff I X S) (hc : Function.Bijective (scalar R X)) (hI : I ≤ Ideal.jacobson ⊥) :
    DG.Arrow (Source.dg X) S.adjoin where
  toMap := c.dgMap
  quasi := by
    letI := finite_complete I Λ hI
    exact c.quasi hc hI

#print axioms finishedIndex
#print axioms quasi
#print axioms arrow
end Coeff
end HigherReconstruction.PCDual.Joint
