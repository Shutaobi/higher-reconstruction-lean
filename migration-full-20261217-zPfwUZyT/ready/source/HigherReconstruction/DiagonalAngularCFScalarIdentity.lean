import HigherReconstruction.DiagonalAngularCFScalarTensor
import HigherReconstruction.DiagonalAngularCFScalarFinite
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.Coefficients
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Motion.Stokes.Configuration
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000
universe z'
variable {k h I : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] [CharZero k] [CharZero h]
variable {K : Type z'} [Field K] [LinearOrder K]

/-- Finite expressions in the actual graph operator factors. Includes
nested graph insertions, coefficient contractions, the ordinary product
and signed sums. This is scalar extension of already selected terms,
not an assertion identifying a global Stokes formula with a graph sum. -/
inductive Expr (k I : Type) [Field k] where
  | atom (v : Exterior k I)
  | plus (a b : Expr k I)
  | times (a b : Expr k I)
  | scale (r : k) (a : Expr k I)
  | applyHit (d : Laurent.Hit k I) (a : Expr k I)
  | graph {b m : ℕ} (j : Fin (b+1) → Weight.Key I) (degree : Vertex b m → ℤ)
      (G : Graph b m) (c : Colour b m I) (args : Vertex b m → Expr k I)

variable (P : Palette k I) (Q : Palette h I) (f : k →+* h)
  (A : Star.Analytic K k) (o : Weight.Labels I)

def eval : Expr k I → Exterior k I
  | .atom v => v
  | .plus a b => eval a + eval b
  | .times a b => eval a * eval b
  | .scale r a => r • eval a
  | .applyHit d a => d.act P (eval a)
  | .graph j d G c x => value P A o j d G c (fun i => eval (x i))

def evalChange : Expr k I → Exterior h I
  | .atom v => map f v
  | .plus a b => evalChange a + evalChange b
  | .times a b => evalChange a * evalChange b
  | .scale r a => f r • evalChange a
  | .applyHit d a => (hit f d).act Q (evalChange a)
  | .graph j d G c x => value Q (A.changeScalar f) o j d G c (fun i => evalChange (x i))

theorem transport (e : Expr k I) :
    evalChange Q f A o e = map f (eval P A o e) := by
  induction e with
  | atom x => rfl
  | plus a b ih jh => simp only [eval,evalChange,ih,jh,map_add]
  | times a b ih jh => simp only [eval,evalChange,ih,jh,map_mul]
  | scale r a ih => simp only [eval,evalChange,ih,scalar_smul]
  | applyHit d a ih => simp only [eval,evalChange,ih,hit_map P Q f]
  | graph j d G c x ih =>
    simp only [eval,evalChange,value_map P Q f]
    congr 1
    funext i
    exact ih i

theorem identity (L R : Expr k I) (eq : eval P A o L = eval P A o R) :
    evalChange Q f A o L = evalChange Q f A o R := by
  rw [transport P,transport P,eq]

#print axioms transport
#print axioms identity
end HigherReconstruction.ContactFormal.HKR.CF.Coefficients
end


