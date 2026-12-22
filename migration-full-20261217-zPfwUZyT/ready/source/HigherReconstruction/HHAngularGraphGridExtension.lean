import HigherReconstruction.HHAngularGraphRHS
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

/-!
The Stokes identity is requested only on nonnegative exponents, before
the positive-tail condition. Varying one exponent may cross a weight
wall, so testing the positive part of the polynomial algebra alone
would not justify the Laurent extension.
-/
def PolyTest (hw : 1 < W) (R : Grid.Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) → ∀ w : List (E P),
    (∀ x ∈ w,0 ≤ x.2) → Grid.LHS R j w = Grid.RHS hw R o j w

def PolyFlip (R : Grid.Table P) : Prop :=
  ∀ (js ks : List (Key I)) (i j : Key I), (∀ x ∈ js++i::j::ks,0 ≤ x.r) →
    ∀ w : List (E P), (∀ x ∈ w,0 ≤ x.2) →
      R (js++i::j::ks) w =
        Weight.χ k ((Grid.deg i-1)*(Grid.deg j-1)) • R (js++j::i::ks) w

namespace Expansion
abbrev Axis (P : Palette k I) := Key I ⊕ E P
def key (P : Palette k I) (j : Key I) : KeyTrack (Axis P) I := (⟨j.s,0,j.e⟩,X (.inl j))
def letter (x : E P) : Track (Axis P) (E P) := ((x.1,0),X (.inr x))
def exps (P : Palette k I) : Var (Axis P) := Sum.elim Weight.Key.r Prod.snd

theorem key_eval (j : Key I) : readK (exps P) (key P j) = j := by
  simp [readK,key,exps]
theorem letter_eval (x : E P) : readG (exps P) (letter x) = x := by
  simp [readG,axis,letter,exps]

theorem key_nat (u : Axis P → ℕ) (j : Key I) :
    0 ≤ (readK (fun i => (u i : ℤ)) (key P j)).r := by simp [readK,key]
theorem letter_nat (u : Axis P → ℕ) (x : E P) :
    0 ≤ (readG (fun i => (u i : ℤ)) (letter x)).2 := by simp [readG,axis,letter]

theorem check {a : Move (Axis P)} {F G : Var (Axis P) → Arrays P}
    (s : Operator P a F) (t : Operator P a G)
    (h : ∀ u : Axis P → ℕ, ∀ w : List (E P), (∀ x ∈ w,0 ≤ x.2) →
      F (fun i => (u i:ℤ)) w = G (fun i => (u i:ℤ)) w) :
    F (exps P) = G (exps P) := by
  funext w
  have l := s (w.map letter)
  have r := t (w.map letter)
  have e : (w.map letter).map (readG (exps P)) = w :=
    by simp only [List.map_map,show readG (exps P) ∘ letter = id from funext letter_eval,List.map_id_fun,id_eq]
  rw [← e]
  apply l.extend r
  intro u
  apply h u
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact letter_nat u x

end Expansion
open Expansion
namespace Regular
variable {hw : 1 < W} {o : Weight.Labels I}

theorem stokes (g : Regular P R) (h : PolyTest hw R o) (j : Fin n → Key I) :
    Grid.LHS R j = Grid.RHS hw R o j := by
  have s := g.lhs (fun i => key P (j i))
  have t := g.rhs hw o (fun i => key P (j i))
  have e := Expansion.check s t (fun u => h _ (fun i => key_nat u (j i)))
  simpa only [key_eval] using e

theorem test (g : Regular P R) (h : PolyTest hw R o) :
    Grid.Test hw R o := fun j _ => g.stokes h j

end Regular
#print axioms Expansion.check
#print axioms Regular.stokes
#print axioms Regular.test
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
