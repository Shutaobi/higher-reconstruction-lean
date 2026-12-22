import HigherReconstruction.HHAngularCFGround
/-! Unspecialized Taylor rows at one ordered tuple: flags labelled by
occurrences, with the angular weight and no hidden Taylor factorial.
Keep the minus sign of −u·h in the input coefficients, not the row. -/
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
open PolyComparison
namespace Stokes
open Finset
namespace Configuration
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

variable [LinearOrder K]

variable (P : Palette k I) (D : Ground k m) (μ : Volumes K k)
abbrev Tickets (I : Type) [Fintype I] [DecidableEq I] (D : Ground k m) :=
  Sheet I D.diagram.sources

def marks (a : Tickets I D) : List (Key I) :=
  (labels D.diagram.sources D.valid.cubic a).map sourceKey

theorem marks_size (a : Tickets I D) : (marks D a).length = D.b+1 := by
  rw [marks,List.length_map,labels_length,D.length]

def hits (a : Tickets I D) := columns m (Edge.ordered D.diagram.sources a)

def emit (a : Tickets I D) (w : List P.S) : Letters k P.S :=
  ((μ D.b m).weight D.frame * Weight.χ k (pureSign D.frame
    (readGround m (w.map P.g)))) • Graph.encode P (Graph.run P (hits D a) w)

theorem ticket (a : Tickets I D) (w : List P.S)
    (u : D.orientation = divide k D.frame) :
    ((D.b+1).factorial:k) •
      ((D.template μ).term P a).graph.asTerm.eval w = emit P D μ a w := by
  change ((D.b+1).factorial:k) •
    (((D.template μ).scalar ((D.template μ).integrate (D.template μ).top)
        * D.orientation (w.map P.g)) • Graph.encode P
      (Graph.inside (List.replicate D.diagram.sources.length ([] : List I)) *
        Graph.run P (hits D a) w)) = _
  rw [D.angular,u,Graph.inside_ok _ (by simp),one_mul,smul_smul,
    mul_left_comm,multiply_back]
  rfl

abbrev Row (K : Type z) [Field K] (P : Palette k I) :=
  Graph.Angular.Term K P

def observe (js : List (Key I)) (w : List P.S) (u : Row K P) : Letters k P.S :=
  if u.labels.map sourceKey = js then
    (js.length.factorial:k) • u.graph.asTerm.eval w else 0

theorem ticket_exact (a : Tickets I D) (w : List P.S)
    (u : D.orientation = divide k D.frame) (js : List (Key I)) :
    observe P js w ((D.template μ).term P a) =
      if marks D a = js then emit P D μ a w else 0 := by
  change (if marks D a = js then (js.length.factorial:k) •
    ((D.template μ).term P a).graph.asTerm.eval w else 0) = _
  split
  · rename_i h
    rw [← h,marks_size,ticket P D μ a w u]
  rfl

#print axioms marks_size
#print axioms ticket
#print axioms ticket_exact
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
