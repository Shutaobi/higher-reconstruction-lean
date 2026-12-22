import HigherReconstruction.HHAngularGraphFibre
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
namespace Ordinary
variable {d : ℤ} {p : Pair} {x : Exterior k I}
variable {F G F' G' : Arrays P} {R T : Grid.Table P} {o : Weight.Labels I}
    {js ks : List (Key I)} {w : List (E P)} {n : ℕ}

def Keys (js : List (Key I)) := ∀ j ∈ js, 0 ≤ j.r
def Grounded (w : List (E P)) := ∀ z ∈ w, 0 ≤ z.2
def Output (P : Palette k I) (u : L P) := ∀ z ∈ u.support, 0 ≤ z.2
def Closed (F : Arrays P) := ∀ w, Grounded w → Output P (F w)
def ClosedTable (R : Grid.Table P) := ∀ js, Keys js → Closed (R js)
def Equal (F G : Arrays P) := ∀ w, Grounded w → F w = G w
def Same (R T : Grid.Table P) := ∀ js, Keys js → Equal (R js) (T js)

theorem Keys.cost (h : Keys js) : 0 ≤ label js := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact h j hj

theorem Grounded.cost (h : Grounded w) : 0 ≤ tag w := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact h j hj

theorem Keys.sub {j : Fin n → Key I} (h : ∀ i,0 ≤ (j i).r)
    (s : Finset (Fin n)) : Keys (Grid.sublist j s) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact h i

theorem mu (P : Palette k I) : Closed (Taylor.mu₀ P) := by
  intro w h z hz
  rw [fibre_iff.mp (binary P w) z hz]
  exact h.cost

theorem closed [LinearOrder K] (C : Charts K P) : ClosedTable C.map := by
  intro l g w h z hz
  rw [fibre_iff.mp (map_grade C l w) z hz]
  exact add_nonneg g.cost h.cost

theorem Equal.binary (P : Palette k I) : Equal (Taylor.mu₀ P) (Taylor.mu₀ P) :=
  fun _ _ => rfl

theorem Equal.brace (p : ℤ) (e : Equal F F') (f : Equal G G') (g : Closed G) :
    Equal (Taylor.brace (wt false P.g) F [(p,G)]) (Taylor.brace (wt false P.g) F' [(p,G')]) := by
  intro w hw
  simp only [Taylor.brace,Taylor.aux]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ h
  have t := Taylor.cuts_eq h
  rw [← t] at hw
  simp only [Grounded,List.forall_mem_append] at hw
  dsimp only
  rw [← f m hw.2.1]
  apply congrArg (_ • ·)
  rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro z hz
  dsimp only
  rw [e _ (by
    simp only [Grounded,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨hw.1,g m hw.2.1 z hz,hw.2.2⟩)]

theorem Equal.bracket (p q : ℤ) (e : Equal F F') (f : Equal G G') (g : Closed F) (u : Closed G) :
    Equal (Taylor.bracket (wt false P.g) p q F G) (Taylor.bracket (wt false P.g) p q F' G') := by
  intro w hw
  rw [Taylor.bracket,Taylor.bracket,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    e.brace q f u w hw,f.brace p e g w hw]

theorem Equal.differential (p : ℤ) (e : Equal F F') (g : Closed F) :
    Equal (dAt P .even p F) (dAt P .even p F') := by
  simp only [dAt,raw,Taylor.δ_eval,Taylor.dg₀_m,Taylor.differential]
  exact (Equal.binary P).bracket 1 p e (mu P) g

#print axioms mu
#print axioms closed
#print axioms Equal.brace
#print axioms Equal.bracket
#print axioms Equal.differential
end Ordinary
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
