import Mathlib.Data.Finset.Option
import HigherReconstruction.HHAngularGraphKeys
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

/-! Mixed monomial rows with the actual unit normalization and no
nonnegative-period restriction. An *ordered* list of input monomials
specifies all aerial vertices. Each outgoing θ arrow is assigned to its
actual index. A present Euler slot contributes its extra Laurent u
before differentiation, not after. -/

variable (o : Weight.Labels I)

def prior (i j : I) : Prop := o (some i) ≤ o (some j)
local instance : DecidableRel (prior o) := fun i j =>
  inferInstanceAs (Decidable (o (some i) ≤ o (some j)))
local instance : IsTrans I (prior o) := ⟨fun _ _ _ h g => Nat.le_trans h g⟩
local instance : IsAntisymm I (prior o) :=
  ⟨fun _ _ h g => Option.some.inj (o.injective (Nat.le_antisymm h g))⟩
local instance : IsTotal I (prior o) := ⟨fun _ _ => Nat.le_total _ _⟩

def letters (j : Weight.Key I) := j.s.eraseNone.sort (prior o)

theorem letters_length (j : Weight.Key I) :
    ((letters o j).length:ℤ) = Weight.theta j.s := by
  rw [letters,Finset.length_sort,Weight.theta,Weight.eta]
  split
  · rename_i h
    rw [Finset.card_eraseNone_of_mem h]
    have t := Finset.card_pos.mpr ⟨none,h⟩
    omega
  · rename_i h
    rw [Finset.card_eraseNone_of_not_mem h,sub_zero]

def aerialInput (k : Type) [Field k] (j : Weight.Key I) : Exterior k I :=
  period k (j.r + Weight.eta j.s) • Unary.wedge k (letters o j)

theorem aerial_hom (j : Weight.Key I) :
    Hom (aerialInput o k j) (aero j) := by
  have h := (Hom.gen (k:=k) (letters o j)).translate (j.r + Weight.eta j.s)
  rw [letters_length] at h
  simpa only [aerialInput,aero,Prod.mk_add_mk,zero_add] using h

variable {P : Palette k I} (js : Fin (b+1) → Weight.Key I) (w : Fin m → E P)

def sample : Inputs (Vertex b m) k I := Sum.elim (aerialInput o k ∘ js) (P.basic ∘ w)
def coord (z : E P) : Pair := (Taylor.internal P false z,Taylor.exterior P z)

theorem sample_hom (t : Vertex b m) :
    Hom (sample o js w t) (Sum.elim (aero ∘ js) (coord ∘ w) t) := by
  cases t with
  | inl i => exact aerial_hom o (js i)
  | inr j => exact Hom.basic P (w j)

abbrev Atom (P : Palette k I) (js : Fin (b+1) → Weight.Key I) (m : ℕ) :=
  {G : Decorated P b m // Binding js G}

variable [LinearOrder K] (μ : Measure K k b m)

def signs (P : Palette k I) (w : Fin m → E P) : Vertex b m → P.S :=
  Sum.elim (fun _ => P.u) (Prod.fst ∘ w)

def mixed (l : List (Atom P js m)) : Exterior k I :=
  evaluate μ (l.map Subtype.val) (signs P w) (sample o js w)

theorem mixed_unit (l : List (Atom P js m)) (j : Fin m) (h : w j = (P.u,0)) :
    mixed o js w μ l = 0 := by
  apply normalized μ _ _ j
  change P.basic (w j) = 1
  rw [h]
  exact P.evenFrame.one

theorem mixed_hom (l : List (Atom P js m)) :
    Hom (mixed o js w μ l) ((∑ j,coord (w j)) + ∑ i,change (js i)) := by
  induction l with
  | nil => exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  | cons G l ih =>
    have h := G.val.packet_hom μ (signs P w) (sample o js w)
      (Sum.elim (aero ∘ js) (coord ∘ w)) (sample_hom o js w)
    rw [G.property.bidegree] at h
    exact ⟨Submodule.add_mem _ h.int ih.int,Submodule.add_mem _ h.ext ih.ext⟩

theorem mixed_support (l : List (Atom P js m)) {z : E P}
    (hz : z ∈ (P.basic.repr (mixed o js w μ l)).support) :
    (∑ i,Geometry.order (js i)) = (m:ℤ)+2*(b+1)-2 ∧
    Taylor.changeInt P false (List.ofFn w) z = ∑ i,intChange (js i) ∧
    Taylor.changeExt P (List.ofFn w) z = ∑ i,extChange (js i) := by
  have h := Hom.coord P (mixed_hom o js w μ l) z hz
  have a := congrArg Prod.fst h
  have c := congrArg Prod.snd h
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,coord,change] at a c
  refine ⟨?_,?_,?_⟩
  · cases l with
    | nil =>
      rw [show mixed o js w μ [] = 0 from rfl,map_zero,Finsupp.support_zero] at hz
      exact (Finset.notMem_empty z hz).elim
    | cons g _ => exact g.property.order_sum
  · simp only [Taylor.changeInt,HigherReconstruction.BarTriangular.degree,List.map_ofFn,List.sum_ofFn,Function.comp_def,a]
    omega
  · simp only [Taylor.changeExt,HigherReconstruction.BarTriangular.degree,List.map_ofFn,List.sum_ofFn,Function.comp_def,c]
    omega

#print axioms letters_length
#print axioms aerial_hom
#print axioms mixed_unit
#print axioms mixed_hom
#print axioms mixed_support

end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
