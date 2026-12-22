import HigherReconstruction.PeifferCountReverse
import HigherReconstruction.HHBarKoszulClass
/-! # The comparison induces the very same cohomology classes in either presentation -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000

namespace Reverse
variable {J : ℤ → Type} [∀ n, Fintype (J n)] {μ : Ops k (Sigma J)}
    (a : KoszulModel.Arrow b e (susp J) μ) (hm : Minimal (susp J) μ)

def source (n : ℤ) : (J n → k) →ₗ[k] KoszulModel.Arrow.source k (susp J) n :=
  (send n).codRestrict _ (send_mem n)

theorem source_bij (n : ℤ) :
    Function.Bijective (source (k:=k) (J:=J) n) := by
  constructor
  · intro x y h
    have h' : send n x = send n y := congrArg Subtype.val h
    funext j
    rw [← send_spec n x j,h',send_spec]
  · intro x
    obtain ⟨v,h⟩ := send_onto n x.val x.property
    exact ⟨v,Subtype.ext h⟩

theorem classes (n : ℤ) (x : J n → k) :
    a.onClasses n (source n x) = (equation a hm).onClasses hm n x := by
  rw [← cycles_cls]
  apply (a.classes_iff n _ _).mpr
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [map_zero,add_zero]
  have h := sent (equation a hm) hm n x
  rw [roundtrip a hm] at h
  exact h

include a in
theorem has : HasMap e b μ hm := by
  refine ⟨readings a,equation a hm,fun n => ?_⟩
  have q := (a.bijective n).comp (source_bij (k:=k) (J:=J) n)
  have h : a.onClasses n ∘ source n = (equation a hm).onClasses hm n :=
    funext (classes a hm n)
  rw [h] at q
  exact q

#print axioms classes
#print axioms has

end Reverse

end HigherReconstruction.ContactDescent.Small.Bridge

