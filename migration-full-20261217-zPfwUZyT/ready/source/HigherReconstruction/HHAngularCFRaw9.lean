import HigherReconstruction.HHAngularCFUnsuspend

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


namespace Unsuspend
variable {S : Type} (g : S → ℤ)

variable [LinearOrder K] (o : Weight.Labels I) (P : Palette k I)
variable (j : Fin (b+1) → Key I) (w : Fin m → E P) (v : Measure K k b m)

/-- Signs of the unsuspended tensor in CF (9). The wedge exchange is a
sign; the optional Euler dual is moved in front of this calculation. -/
def tensorExponent (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ) : ℤ :=
  ((∑ i,originalDegree G c d i) - 1) * (m:ℤ) + (∑ e,operator G c d e) - exchanges b m

def term9 (s : Top b m) (c : Colour b m I) : Exterior k I :=
  let G := frame s
  let scalar := v.weight G * ((Fintype.card (Choices G c):k) *
    Weight.χ k (eulerMove o (profile j) + tensorExponent G c (exactDegree P j w)))
  let flags := fun t => (arrival G t).map fun e => (flag (c e)).hit k
  scalar • Laurent.wedge P flags (vertices b m) (sample o j w)

def sum9 : Exterior k I :=
  ∑ t : Index (profile j) m, term9 o P j w v t.val.1 t.val.2

def row9 (vol : Volumes K k) : Grid.Table P
  | [] => 0
  | a::l => fun w => P.basic.repr (sum9 o P (b:=l.length) (a::l).get w.get (vol l.length w.length))

theorem passage9 (s : Top b m) (c : Colour b m I) :
    contribution P o j w v s c =
      Weight.χ k (CF.suspend (groundDegree (exactDegree P j w))) • term9 o P j w v s c := by
  simp only [contribution,term9,← mul_smul]
  congr 1
  rw [show exponent (frame s) c (exactDegree P j w) =
      tensorExponent (frame s) c (exactDegree P j w) + CF.suspend (groundDegree (exactDegree P j w)) by rfl,
    ← add_assoc,Weight.sign_sum (k:=k) (eulerMove o _ + _)]
  ring

theorem sum_passage :
    integral P o j w v =
      Weight.χ k (CF.suspend (groundDegree (exactDegree P j w))) • sum9 o P j w v := by
  simp only [integral,sum9,smul_sum,passage9]

theorem raw9 (vol : Volumes K k) :
    top o P vol = undo (row9 o P vol) := by
  funext js a
  match js with
  | [] => simp [top,undo,row9]
  | h::l =>
    change _ = koszulSign k (twist (susp P) a) • row9 o P vol (h::l) a
    simp only [top,row9,sum_passage,map_smul,from_list]
    rfl

#print axioms passage9
#print axioms sum_passage
#print axioms raw9
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
