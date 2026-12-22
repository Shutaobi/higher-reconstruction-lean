import HigherReconstruction.HHBarCharHExtNil
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

namespace Intrinsic
variable {A B : Type*} [Ring A] [Ring B] [Module k A] [Module k B]

/-- No chosen coordinates, period or generators appear in the definition. -/
def square (k A : Type*) [Field k] [Ring A] [Module k A] : Submodule k A :=
  Submodule.span k {z | ∃ x y : A, IsNilpotent x ∧ IsNilpotent y ∧ x*y=z}

theorem times {x y : A} (hx : IsNilpotent x) (hy : IsNilpotent y) :
    x*y ∈ square k A := Submodule.subset_span ⟨x,y,hx,hy,rfl⟩

theorem square_map (e : A →ₗ[k] B)
    (h : ∀ x y, IsNilpotent x → IsNilpotent y → e (x*y) ∈ square k B)
    {z : A} (hz : z ∈ square k A) : e z ∈ square k B :=
  show z ∈ (square k B).comap e from
    (Submodule.span_le.mpr (fun _ ⟨x,y,hx,hy,l⟩ => by
      subst_vars;exact h x y hx hy) : square k A ≤ (square k B).comap e) hz

theorem kill {V : Type*} [AddCommGroup V] [Module k V] (e : A →ₗ[k] V)
    (h : ∀ x y, IsNilpotent x → IsNilpotent y → e (x*y)=0)
    {z : A} (hz : z ∈ square k A) : e z=0 :=
  show z ∈ LinearMap.ker e from
    (Submodule.span_le.mpr (fun _ ⟨x,y,hx,hy,l⟩ => by
      subst_vars;exact h x y hx hy) : square k A ≤ LinearMap.ker e) hz

/-- Degree-one part of N / N²: take the degree-one nilspace D,
then divide by the intersection with all products of nilpotents. -/
abbrev Tangent (D : Submodule k A) := D ⧸ ((square k A).comap D.subtype)

def recognize {V : Type*} [AddCommGroup V] [Module k V] (D : Submodule k A)
    (f : A →ₗ[k] V) (h : ∀ z ∈ D, f z=0 ↔ z ∈ square k A)
    (onto : ∀ v, ∃ z ∈ D, f z=v) : Tangent D ≃ₗ[k] V := by
  let t := f.comp D.subtype
  have ht : Function.Surjective t := by
    intro v
    obtain ⟨z,hz,e⟩ := onto v
    exact ⟨⟨z,hz⟩,e⟩
  have hu : (square k A).comap D.subtype = LinearMap.ker t :=
    Submodule.ext (fun z => (h z.val z.property).symm)
  unfold Tangent
  rw [hu]
  exact t.quotKerEquivOfSurjective ht

#print axioms square_map
#print axioms recognize
end Intrinsic
end HExt
end HigherReconstruction.Characteristic.K
