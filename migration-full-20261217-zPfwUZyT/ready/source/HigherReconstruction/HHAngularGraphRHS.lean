import HigherReconstruction.HHAngularGraphLHS
import HigherReconstruction.OddRoofGridAffine
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)
variable {n W : ℕ} {R : Grid.Table P}

namespace Regular
variable (hw : 1 < W) (o : Weight.Labels I)

theorem pair (g : Regular P R) (i j : KeyTrack J I) (ks : List (KeyTrack J I)) :
    Operator P (i.2+j.2+tally ks) (fun z =>
      Grid.reducePair hw R o (readK z i) (readK z j) (ks.map (readK z))) := by
  have e (x : KeyTrack J I) (z : Var J) : readK z x = Grid.rise x.1 (eval z x.2) := rfl
  simp only [e, Grid.Plane.finite_affine]
  apply Operator.family
  intro t _
  have m := g ((t,i.2+j.2)::ks)
  rw [tally_cons] at m
  simp only [List.map_cons,e,map_add] at m
  apply Operator.scale m
  exact ((Scalar.fixed _).add ((Scalar.int i.2).mul (Scalar.fixed _))).add
    ((Scalar.int j.2).mul (Scalar.fixed _))

theorem inside (g : Regular P R) (js ks : List (KeyTrack J I)) :
    Operator P (tally js + tally ks) (fun z =>
      Grid.inside hw R o (js.map (readK z)) (ks.map (readK z))) := by
  match js with
  | [] | [_] | _::_::_::_ =>
    simp only [List.map_nil,List.map_cons,Grid.inside]
    exact Operator.zero _ _
  | [i,j] =>
    simp only [List.map_cons,List.map_nil,Grid.inside,tally,List.sum_cons,List.sum_nil,add_zero]
    exact g.pair hw o i j ks

theorem rhs (g : Regular P R) (j : Fin n → KeyTrack J I) :
    Operator P (∑ i,(j i).2) (fun z => Grid.RHS hw R o (fun i => readK z (j i))) := by
  unfold Grid.RHS
  apply Operator.family
  intro s _
  have t := g.inside hw o (chunk j s) (chunk j sᶜ)
  rw [chunk_split] at t
  simp only [Stable.shuffle j s,chunk_sub]
  exact t.mul _
end Regular
#print axioms Regular.pair
#print axioms Regular.inside
#print axioms Regular.rhs
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
