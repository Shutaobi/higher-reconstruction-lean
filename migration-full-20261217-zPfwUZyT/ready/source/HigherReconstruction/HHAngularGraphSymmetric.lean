import HigherReconstruction.HHAngularGraphDG
import HigherReconstruction.OddRoofSymContact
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
open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

namespace Regular

theorem permuted (g : Regular P R) (js : Fin n → KeyTrack J I) (π : Equiv.Perm (Fin n)) :
    Operator P (∑ i,(js i).2) (fun z =>
      Grid.Sym.orientation k (readK z ∘ js) π • R (List.ofFn ((readK z ∘ js) ∘ π))) := by
  have e := g (List.ofFn (js ∘ π))
  rw [tally_fn,show ∑ i, ((js ∘ π) i).2 = ∑ i, (js i).2 from
    Equiv.sum_comp π (fun i => (js i).2)] at e
  simp only [List.map_ofFn] at e
  have m (z : Var J) : Grid.Sym.orientation k (readK z ∘ js) π =
      Grid.Sym.orientation k (Prod.fst ∘ js) π :=
    Grid.Sym.orient_ext k _ _ π (fun _ => rfl)
  simp only [m]
  exact e.mul _

theorem average (g : Regular P R) : Regular P (Grid.Sym.average R) := by
  intro J js
  have t := tally_fn js.get
  rw [List.ofFn_get] at t
  have e (z : Var J) : js.map (readK z) = List.ofFn (readK z ∘ js.get) := by
    rw [← List.map_ofFn,List.ofFn_get]
  simp only [t,e,Grid.Sym.average_at]
  apply Operator.mul
  apply Operator.family
  intro π _
  exact g.permuted js.get π

theorem average_test {hw : 1 < W} {o : Weight.Labels I} (g : Regular P R)
    (p : PolyTest hw (Grid.Sym.average R) o) :
    Grid.Test hw (Grid.Sym.average R) o :=
  Regular.test (P:=P) (R:=Grid.Sym.average R) (average g) p

theorem average_dg {hw : 1 < W} {o : Weight.Labels I} (g : Regular P R)
    (c : Grid.Certified W R) (p : PolyTest hw (Grid.Sym.average R) o) :
    (Grid.series hw (Grid.Sym.certified c)).DG o :=
  Grid.Sym.dg hw c (g.average_test p)

end Regular
#print axioms Regular.permuted
#print axioms Regular.average
#print axioms Regular.average_test
#print axioms Regular.average_dg
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
