import HigherReconstruction.PeifferCountUniqueness
/-! # Mixed comparison is constructed by going through one descended minimal source -/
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

universe i j
variable {J : ℤ → Type} [∀ n, Fintype (J n)]
    {B' : Type j} [Fintype B'] [DecidableEq B'] {c : B' → P k B'}
    {L : Type v} {R : Type z} {g : L → ℤ} {h : R → ℤ} {r : Ops k L} {s : Ops k R}

theorem composite (p : Common J e b c) (a : Comparison.{u,w,v} b e)
    (d : Comparison.{u,j,z} c e) (hr : Plain g r) (hs : Plain h s)
    (x : KoszulModel.Arrow b e g r) (y : KoszulModel.Arrow c e h s) :
    Nonempty (Route g h r s) := by
  obtain ⟨μ,hm,t,t'⟩ := p
  obtain ⟨U⟩ := route a hm hr t x
  obtain ⟨V⟩ := route d hm hs t' y
  exact ⟨U.symm.trans V⟩

#print axioms composite

end HigherReconstruction.ContactDescent.Small.Bridge

