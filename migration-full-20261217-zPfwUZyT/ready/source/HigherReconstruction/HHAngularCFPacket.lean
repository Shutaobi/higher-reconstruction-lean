import HigherReconstruction.HHAngularCFColours
/-! Concrete decorations, no signed-weight oracle. The coefficient
contains the source occurrence count, the Euler reorder, the original
slot-wise sign from (9) and the bar suspension. It is independent of
all integral powers after taking parity. -/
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

variable (P : Palette k I) (o : Weight.Labels I)
    (G : Graph b m) (c : Colour b m I) (a : Profile b I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P)

def parityDegree (v : Vertex b m → P.S) : Vertex b m → ℤ :=
  Sum.elim (fun i => Weight.theta (a i).1) (fun l => P.g (v (.inr l)) + 1)

def exactDegree : Vertex b m → ℤ :=
  Sum.elim (fun i => (aero (j i)).1) (Taylor.internal P false ∘ w)

def eulerMove : ℤ :=
  ∑ i, Weight.eta (a i).1 * (Weight.aboveCount o none (a i).1 : ℤ)

def prefactor (v : Vertex b m → P.S) : k :=
  (multiplicity a : k) * Weight.χ k
    (eulerMove o a + exponent G c (parityDegree P a v))

theorem parity_at (v : Vertex b m) :
    exactDegree P j w v ≡ parityDegree P (profile j) (signs P w) v [ZMOD 2] := by
  cases v with
  | inl i =>
    change 2 * ((j i).r + Weight.eta (j i).s) + Weight.theta (j i).s ≡
      Weight.theta (j i).s [ZMOD 2]
    unfold Int.ModEq; omega
  | inr t =>
    change P.g (w t).1 + 2 * (w t).2 + 1 ≡ P.g (w t).1 + 1 [ZMOD 2]
    unfold Int.ModEq; omega

theorem prefactor_eq (h : binds G c (profile j)) :
    prefactor P o G c (profile j) (signs P w) =
      (Fintype.card (Choices G c) : k) * Weight.χ k
        (eulerMove o (profile j) + exponent G c (exactDegree P j w)) := by
  rw [h.occurrences,prefactor]
  exact congrArg (_ * ·) (Weight.sign_congr ((exponent_mod G c (parity_at P j w)).symm.add_left _))

def arrival (t : Vertex b m) :=
  (reverseSlots b m).filter fun e => G.dst e = t

def decorate : Decorated P b m where
  toGraph := G
  label e := flag (c e)
  incomingOrder := arrival G
  distinct _ := slots_unique.filter _
  incidence t e := by simp [arrival,slots_total]
  order := vertices b m
  unique := vertices_unique
  complete := vertices_complete
  prefactor := prefactor P o G c a

theorem binding :
    Binding j (decorate P o G c a) ↔ binds G c (profile j) := by
  constructor
  · intro h i
    constructor
    · intro x
      exact (exterior_fibre G c i x).symm.trans (congrArg (fun f => f x) (h.exps i))
    · exact (ordinary_fibre G c i).symm.trans (h.eta i)
  intro h
  constructor
  · intro e
    change flag (c e) ≠ _
    cases c e <;> simp [flag]
  · intro i
    ext x
    exact (exterior_fibre G c i x).trans ((h i).1 x)
  · intro i
    exact (ordinary_fibre G c i).trans (h i).2

theorem decorated_inj {G G' : Graph b m} {c c' : Colour b m I}
    (e : decorate P o G c a = decorate P o G' c' a) : G = G' ∧ c = c' := by
  refine ⟨congrArg Decorated.toGraph e,?_⟩
  funext t
  exact flag_inj (congrArg (fun r : Decorated P b m => r.label t) e)

#print axioms parity_at
#print axioms prefactor_eq
#print axioms binding
#print axioms decorated_inj
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
