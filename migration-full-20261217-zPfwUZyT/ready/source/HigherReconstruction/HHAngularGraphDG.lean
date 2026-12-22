import HigherReconstruction.HHAngularGraphFlip
import HigherReconstruction.HHAngularGraphRoll
import HigherReconstruction.HHAngularGraphPureMotion
import HigherReconstruction.DiagonalAngularStarSchedule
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

variable [LinearOrder K] (A : Program K P) (o : Weight.Labels I)

def NormalizedVolume (A : Program K P) : Prop := ∀ m, Star.Normalized (A.μ 0 m)

theorem higher_regular : Regular P (A.higher o) := by
  intro J js
  by_cases h : Program.Cubic (js.map Prod.fst)
  · simp only [Program.higher,cubic_shift,if_pos h]
    exact cubic_regular A.geometry P js
  simp only [Program.higher,cubic_shift,if_neg h]
  exact row_regular A.mixed o A.μ js

theorem table_regular (h : NormalizedVolume A) : Regular P (A.table o) := by
  intro J js
  match js with
  | [] => exact Operator.zero P _
  | [j] =>
    have e := row_regular (Star.withRows o A.mixed) o A.μ [j]
    simp only [List.map_cons,List.map_nil,Star.withRows_singleton o A.mixed A.μ h] at e
    exact e
  | i::j::l => exact higher_regular A o (i::j::l)

theorem dg (hw : 1 < W) (h : NormalizedVolume A) (f : PolyFlip (A.table o))
    (p : PolyTest hw (A.table o) o) : (A.series o hw).DG o :=
  Regular.dg (P:=P) (R:=A.table o) (table_regular A o h) (A.certified o W) f p

#print axioms higher_regular
#print axioms table_regular
#print axioms dg
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
