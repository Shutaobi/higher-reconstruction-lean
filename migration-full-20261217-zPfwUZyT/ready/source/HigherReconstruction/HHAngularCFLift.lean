import HigherReconstruction.HHAngularCFSpace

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



namespace Cross
namespace Matrix
open Grid.CFSource


variable (o : Weight.Labels I) (G : Graph b m)

def crossPrefix (D : Vertex b m → ℤ) (v : Vertex b m) : ℤ :=
  ∑ u, if address u < address v then D u else 0

def bump (D : Vertex b m → ℤ) (v : Vertex b m) (r : ℤ) : Vertex b m → ℤ :=
  fun u => D u - if v = u then r else 0

/-- Extension to a specified factor of the actual algebraic tensor
product, with the Koszul convention. D records current grades and r
is minus the derivative degree. -/
def liftAt (D : Vertex b m → ℤ) (v : Vertex b m) (r : ℤ)
    (F : Module.End k (LP k I)) : Module.End k (Space k I b m) :=
  Weight.χ k (-r*crossPrefix D v) • operate (fun u => if u = v then F else LinearMap.id)

/-- Single colour of the tensor τ. The source and target are distinct. -/
def tauOne (D : Vertex b m → ℤ) (e : Slot b m) (x : Option I) :
    Module.End k (Space k I b m) :=
  Weight.χ k (axisDegree x) •
    (liftAt (bump D (G.dst e) (axisDegree x)) (.inl (G.src e))
      (1-axisDegree x) (Grid.CFSource.dual o x)).comp
    (liftAt D (G.dst e) (axisDegree x) (Grid.CFSource.coord o x))

def advance (D : Vertex b m → ℤ) (e : Slot b m) (x : Option I) : Vertex b m → ℤ :=
  bump (bump D (G.dst e) (axisDegree x)) (.inl (G.src e)) (1-axisDegree x)

/-- Degree-by-degree realization of the whole τ word. Each term of
the sum is an actual k-linear composition on the vertex tensor product. -/
def iterate (D : Vertex b m → ℤ) : List (Slot b m) → Module.End k (Space k I b m)
  | [] => LinearMap.id
  | e::l => ∑ x : Option I,
      (iterate (advance G D e x) l).comp (tauOne o G D e x)

theorem single (D : Vertex b m → ℤ) (e : Slot b m) :
    (iterate o G D [e] : Module.End k (Space k I b m)) = ∑ x, tauOne o G D e x := by
  simp [iterate]

theorem advance_degree (D : Vertex b m → ℤ) (e : Slot b m) (x : Option I) :
    ∑ u, advance G D e x u = (∑ u,D u) - 1 := by
  simp only [advance,bump,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true]
  ring

#print axioms single
#print axioms advance_degree
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
