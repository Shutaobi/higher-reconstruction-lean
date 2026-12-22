import HigherReconstruction.PeifferCountStep

/-! The comparison between two existing normalized minimal sources
is constructed on their original residual zigzag. The left source
itself is transported; no third minimal model, cohomology coordinates
for an auxiliary object, or existence theorem is taken as input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open FormalDiagonalHessian
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open PointRecovery.Morita (Zigzag)

variable {k : Type} [Field k] {I J A B : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {b : I → P k I} {c : J → P k J} {e : Bool}
  {g : A → ℤ} {h : B → ℤ} {m : Ops k A} {n : Ops k B}

theorem route_of_existing_residual_models31
    (crossing : Crossing.{0,0} k) (cmp : Uniqueness.{0,0} k)
    (z : Zigzag (HExt.model b e) (HExt.model c e))
    (src : Plain g m) (tgt : Plain h n)
    (x : KoszulModel.Arrow b e g m) (y : KoszulModel.Arrow c e h n) :
    Nonempty (Route g h m n) := by
  have hx : Nonempty (ToTarget g m (graded k I e) (operations b e)) :=
    ⟨asTarget x⟩
  have path :=
    crossing.path z src (present b e) (present c e)
  obtain ⟨x'⟩ := path.mp hx
  obtain ⟨F,hF,inv,chain⟩ := cmp src tgt (target_valid c e) x' (asTarget y)
  exact ⟨Route.ofArray F hF inv chain⟩

#print axioms route_of_existing_residual_models31
end HigherReconstruction.ContactDescent.Small.Bridge
end
