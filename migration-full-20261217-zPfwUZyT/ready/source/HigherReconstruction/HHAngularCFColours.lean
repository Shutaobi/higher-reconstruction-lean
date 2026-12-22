import HigherReconstruction.HHAngularCFOps
/-! Exhaustion of the dual labels. A θ-coordinate (degree one)
has an even dual and may repeat; the even period u has odd dual
and can occur at most once at each aerial vertex. -/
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


abbrev Profile (b : ℕ) (I : Type) :=
  Fin (b+1) → Finset (Option I) × (I →₀ ℕ)

def profile (j : Fin (b+1) → Key I) : Profile b I := fun i => ((j i).s,(j i).e)

def flag : Option I → Label I
  | none => .ordinary
  | some x => .exterior x

theorem flag_inj : Function.Injective (@flag I) := by
  intro x y h
  cases x <;> cases y <;> simp [flag] at *
  exact h

def outgoing (G : Graph b m) (i : Fin (b+1)) :=
  univ.filter fun e => G.src e = i

def fibre (G : Graph b m) (c : Colour b m I) (i : Fin (b+1)) (x : Option I) :=
  (outgoing G i).filter fun e => c e = x

def binds (G : Graph b m) (c : Colour b m I) (a : Profile b I) : Prop :=
  ∀ i, (∀ x, (fibre G c i (some x)).card = (a i).2 x) ∧
    ((fibre G c i none).card:ℤ) = Weight.eta (a i).1

variable (G : Graph b m) (c : Colour b m I) (a : Profile b I)

theorem exterior_fibre (i : Fin (b+1)) (x : I) :
    (∑ e ∈ outgoing G i,(flag (c e)).exps) x = (fibre G c i (some x)).card := by
  have u (e : Slot b m) : (flag (c e)).exps x = if c e = some x then 1 else 0 := by
    cases c e <;> simp [flag,Label.exps,Finsupp.single_apply]
  rw [Finsupp.finset_sum_apply,fibre]
  simp only [u,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem ordinary_fibre (i : Fin (b+1)) :
    (∑ e ∈ outgoing G i,(flag (c e)).periods) = ((fibre G c i none).card:ℤ) := by
  have u (e : Slot b m) : (flag (c e)).periods = if c e = none then 1 else 0 := by
    cases c e <;> rfl
  rw [fibre]
  simp only [u,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem dual_debit (i : Fin (b+1)) :
    (∑ e,if G.src e = i then dual c e else 0) = -((fibre G c i none).card:ℤ) := by
  rw [← sum_filter,← ordinary_fibre,← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  rw [dual]
  cases c e <;> simp [flag,axisDegree,Label.periods]

variable {G c a}

theorem binds.one (h : binds G c a) (i : Fin (b+1)) (e e' : Slot b m)
    (s : G.src e = i) (t : G.src e' = i) (u : c e = none) (v : c e' = none) :
    e = e' := by
  have q := (h i).2
  have l : (fibre G c i none).card ≤ 1 := by
    unfold Weight.eta at q
    split at q <;> omega
  exact card_le_one.mp l e (by simp [fibre,outgoing,s,u]) e' (by simp [fibre,outgoing,t,v])

theorem binds.total_degree {j : Fin (b+1) → Key I}
    (h : binds G c (profile j)) (w : Fin m → E P) (i : Fin (b+1)) :
    originalDegree G c (Sum.elim (fun t => (aero (j t)).1) (Taylor.internal P false ∘ w)) i =
      Grid.deg (j i)+1 := by
  rw [originalDegree,dual_debit,(h i).2]
  simp only [Sum.elim_inl,profile,aero,Grid.deg,Weight.deg,Weight.theta]
  ring

def multiplicity (a : Profile b I) : ℕ := ∏ i, ∏ x, ((a i).2 x).factorial

/-- Occurrences are temporarily distinguished only to evaluate the
iterated left derivative. For a fixed color assignment these choices
are precisely independent permutations of the equally coloured
outgoing arrows at every source. -/
abbrev Choices (G : Graph b m) (c : Colour b m I) :=
  (i : Fin (b+1)) → (x : Option I) → Equiv.Perm ↥(fibre G c i x)

theorem binds.occurrences (h : binds G c a) :
    Fintype.card (Choices G c) = multiplicity a := by
  unfold Choices
  rw [Fintype.card_pi,multiplicity]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_pi,Fintype.prod_option]
  simp only [Fintype.card_perm,Fintype.card_coe,(h i).1]
  have t := (h i).2
  have e : (fibre G c i none).card = 0 ∨ (fibre G c i none).card = 1 := by
    unfold Weight.eta at t
    split at t <;> omega
  rcases e with e|e <;> simp [e]

#print axioms exterior_fibre
#print axioms ordinary_fibre
#print axioms dual_debit
#print axioms binds.one
#print axioms binds.total_degree
#print axioms binds.occurrences
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
