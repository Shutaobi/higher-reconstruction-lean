import HigherReconstruction.OTLabel
import HigherReconstruction.OTAction
import HigherReconstruction.NWOrbit

/-!
# Single-side data and the family of all labeled Hochschild submodules
The optional predicate on sides restricts the algebraic data to any geometric subclass.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open PCDual.GZ.Jacobi.Weights
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient.Recognition
variable {k : Type} [Field k]
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite

open Standard
attribute [local instance] neActual
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure OrbitSide (k : Type) [Field k] where
  T : Type
  [ring : CommRing T]
  [alg : Algebra k T]
  [loc : IsLocalRing T]
  [noeth : IsNoetherianRing T]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal T) T]
  [domain : IsDomain T]
  G : Type
  [add : AddCommGroup G]
  [ground : Module k G]
  [base : Module T G]
  [tower : IsScalarTower k T G]
  [finite : Module.Finite T G]
  [ne : Nontrivial G]
  [noCorner : IsEmpty (Corner T G)]
  B : Locus T G
  res : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T))
  s : (balanced ((C T G).data k)).Choice
  p : ResidueDual.Chart.Duality (Standard.source k B.generator res).chart
    (Standard.cech k B.generator res) (pull (actual k) (Kernel.actions s))
  f : FullPresentation G res
  u : (balanced ((C T G).data k)).Choice

attribute [instance] OrbitSide.ring OrbitSide.alg OrbitSide.loc OrbitSide.noeth OrbitSide.complete
  OrbitSide.domain OrbitSide.add OrbitSide.ground OrbitSide.base OrbitSide.tower OrbitSide.finite
  OrbitSide.ne OrbitSide.noCorner

namespace OrbitSide

variable {A : Type} [Ring A] [Algebra k A] (K : Series.Pack k A)
    (P : OrbitSide k → Prop)

abbrev algebra (X : OrbitSide k) := (C X.T X.G).A k

def classAt (X : OrbitSide k) (α : X.algebra ≃ₐ[k] A) : Set K.chart.actions.HH3 :=
  labeled ((C X.T X.G).data k) (Standard.target k X.B.generator X.res)
    (X.p.relabel (actual k)) K α X.u

def family : Set (Set K.chart.actions.HH3) :=
  {s | ∃ X : OrbitSide k, P X ∧ ∃ α : X.algebra ≃ₐ[k] A, X.classAt K α = s}

theorem relabel (X : OrbitSide k) (α : X.algebra ≃ₐ[k] A) (σ : A ≃ₐ[k] A) :
    K.chart.pushed K.chart σ (X.classAt K α) = X.classAt K (α.trans σ) := by
  unfold classAt labeled
  exact Parameter.pushed_chain _ _ _ _ _ _

theorem closed (σ : A ≃ₐ[k] A) (s : family K P) :
    K.chart.pushed K.chart σ s.val ∈ family K P := by
  obtain ⟨X,h,α,he⟩ := s.property
  exact ⟨X,h,α.trans σ,by rw [←he,relabel]⟩

#print axioms family
#print axioms closed
end OrbitSide
end HigherReconstruction.PeifferBar.Adjoined
