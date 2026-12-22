import HigherReconstruction.HHAngularGraphSubstitute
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

abbrev Track (J X : Type) := X × Move J
def tally {X : Type} (w : List (Track J X)) := (w.map Prod.snd).sum

def readG (z : Var J) (x : Track J (E P)) := axis x.1 x.2 z
def readK (z : Var J) (x : Track J (Key I)) : Key I := { x.1 with r := x.1.r + eval z x.2 }

def Operator (P : Palette k I) (b : Move J) (F : Var J → Arrays P) :=
  ∀ w : List (Track J (E P)), Wave P (b+tally w) (fun z => F z (w.map (readG z)))

def Regular (P : Palette k I) (R : Grid.Table P) :=
  ∀ {J : Type} (js : List (Track J (Key I))), Operator P (tally js) (fun z => R (js.map (readK z)))

theorem tally_append {X : Type} (l r : List (Track J X)) :
    tally (l++r) = tally l + tally r := by simp [tally]

theorem tally_cons {X : Type} (x : Track J X) (l : List (Track J X)) :
    tally (x::l) = x.2 + tally l := by simp [tally]

theorem tally_fn {X : Type} {n : ℕ} (u : Fin n → Track J X) :
    tally (List.ofFn u) = ∑ i,(u i).2 := by
  simp only [tally,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

def Stable (p : Var J → ℤ) := ∀ z, Int.ModEq 2 (p z) (p 0)

namespace Stable
variable {p q : Var J → ℤ}

theorem fixed (c : ℤ) : Stable (fun _ : Var J => c) := fun _ => Int.ModEq.refl _

theorem add (u : Stable p) (v : Stable q) : Stable (fun z => p z + q z) := fun z => (u z).add (v z)
theorem sub (u : Stable p) (v : Stable q) : Stable (fun z => p z - q z) := fun z => (u z).sub (v z)
theorem mul (u : Stable p) (v : Stable q) : Stable (fun z => p z * q z) := fun z => (u z).mul (v z)

theorem sign (u : Stable p) (z : Var J) : koszulSign k (p z) = koszulSign k (p 0) := by
  rw [koszulSign,koszulSign,show p z % 2 = p 0 % 2 from u z]

theorem letter (x : Track J (E P)) : Stable (fun z => wt false P.g (readG z x)) := by
  intro z
  change _ % 2 = _ % 2
  dsimp only [readG,axis,wt,step]
  omega

theorem word (w : List (Track J (E P))) :
    Stable (fun z => degree (wt false P.g) (w.map (readG z))) := by
  induction w with
  | nil => exact fixed 0
  | cons a l h =>
    simp only [List.map_cons,degree,List.sum_cons]
    exact (letter a).add h

end Stable

namespace Operator
variable {a b : Move J} {F G : Var J → Arrays P}

theorem zero (P : Palette k I) (a : Move J) : Operator P a (fun _ => 0) :=
  fun _ => Wave.zero _ _

theorem add (u : Operator P a F) (v : Operator P a G) :
    Operator P a (fun z => F z + G z) := fun w => (u w).add (v w)

theorem sub (u : Operator P a F) (v : Operator P a G) :
    Operator P a (fun z => F z - G z) := fun w => (u w).sub (v w)

theorem scale {r : Var J → k} (u : Operator P a F) (v : Scalar r) :
    Operator P a (fun z => r z • F z) := fun w => (u w).scale v

theorem mul (u : Operator P a F) (r : k) : Operator P a (fun z => r • F z) :=
  u.scale (Scalar.fixed r)

theorem family {B : Type*} (s : Finset B) {t : B → Var J → Arrays P}
    (h : ∀ i ∈ s, Operator P a (t i)) :
    Operator P a (fun z => ∑ i ∈ s,t i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero P a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem insertion (u : Operator P a F) (v : Operator P b G) (l m r : List (Track J (E P))) :
    Wave P ((a+b)+tally (l++(m++r))) (fun z => Finsupp.linearCombination k
      (fun x => F z (l.map (readG z) ++ x::r.map (readG z))) (G z (m.map (readG z)))) := by
  rw [tally_append,tally_append,show a+b+(tally l+(tally m+tally r)) =
    a+tally l+tally r+(b+tally m) by abel]
  apply (v m).substitution (a+tally l+tally r)
    (fun z x => F z (l.map (readG z) ++ x::r.map (readG z)))
  intro x
  have e := u (l ++ (x,b+tally m)::r)
  rw [tally_append,tally_cons] at e
  dsimp only at e
  rw [show a+(tally l+(b+tally m+tally r)) = a+tally l+tally r+(b+tally m) by abel] at e
  simp only [List.map_append,List.map_cons] at e
  exact e

end Operator
#print axioms tally_fn
#print axioms Stable.word
#print axioms Operator.insertion
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
