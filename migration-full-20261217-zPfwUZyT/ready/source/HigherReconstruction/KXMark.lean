import HigherReconstruction.KXSingle
/-! Identity provenance before and after scalar passage. An unmarked
typed slot of degree −1 is not sufficient: the rank-one return must
be the chosen identity in the original minimal enhancement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.ActiveRows BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T) {N : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5200

/-- The only extra equality is on the genuine selected signed product,
not on a preassigned padded unit matrix. It may be read off directly
from the given retraction in the chosen minimal category. -/
def Genuine (L : Layout Slot.{u} N) (o : Slot.{u}) (i : Fin 4)
    (m : Ops k S.labels.Label) (ε x y : Mat k S.labels.Label N) : Prop :=
  ∀ r, L.active i = {r} →
    comp m 0 ε 0 x y r r = S.row o o 0 (D.dg.ident (S.labels.obj o))

variable {L : Layout Slot.{u} N}

theorem genuine_iff {o : Slot.{u}} {i : Fin 4} {m : Ops k S.labels.Label}
    {δ ε x y h u : Mat k S.labels.Label N} (z : ContactDescent.Small.Minimal S.labels.degree m)
    (s : ∃ r, L.active i = {r} ∧ L.atSlot i r = o)
    (a : L.Typed S.matrixIncidence i i u) (d : δ = 0)
    (b : diff m δ δ h = comp m δ ε δ x y - u) :
    S.Genuine L o i m ε x y ↔ Nonempty (Mark L S.unitLabel o i u) := by
  have q := singleton_return z d b
  constructor
  · intro H
    obtain ⟨r,hr,ho⟩ := s
    refine ⟨⟨r,hr,ho,(singleton_eq hr a _).mpr ?_⟩⟩
    exact (congrFun (congrFun q r) r).symm.trans ((H r hr).trans (S.unit_at o))
  · rintro ⟨U⟩ r hr
    have e : U.r = r := Finset.singleton_inj.mp (U.singleton.symm.trans hr)
    subst r
    rw [q,S.unit_at]
    exact (singleton_eq U.singleton a _).mp U.diagonal

variable {e t : Slot.{u}} {V : Type w} {a : V → ℤ} {fgt : Slot.{u} → Slot.{u}}
    (R : ChosenGenerator k S.labels.Label V N S.matrixIncidence t)
    (v : R.Valid L fgt e S.labels.degree a)
    (z : ContactDescent.Small.Minimal S.labels.degree R.base)

/-- Genuine means the actual original products are the identity in
the respective singleton cells. Both products keep their signs. -/
structure GenuinePair (L : Layout Slot.{u} N) (e : Slot.{u}) : Prop where
  first : S.Genuine L t 0 R.base (R.cells.twist 2) R.cells.inT R.cells.outT
  second : S.Genuine L e 1 R.base (R.cells.twist 3) R.cells.inE R.cells.outE

include v z in
theorem pair_iff :
    S.GenuinePair R L e ↔
      Nonempty (Mark L S.unitLabel t 0 R.cells.t) ∧
      Nonempty (Mark L S.unitLabel e 1 R.cells.e) := by
  have p := S.genuine_iff z v.chosen.t_cell v.incidence.unitT v.incidence.t_zero v.thick.t_back
  have q := S.genuine_iff z v.chosen.e_cell v.incidence.unitE v.incidence.e_zero v.thick.e_back
  exact ⟨fun x => ⟨p.mp x.first,q.mp x.second⟩,
    fun y => ⟨p.mpr y.1,q.mpr y.2⟩⟩

variable {l : Type z} [Field l] {b : Type a} [Field b]
    (R₀ : ChosenGenerator l S.labels.Label V N S.matrixIncidence t)

include v z in
theorem pair_over (f : l →+* k) (j : l →+* b) (same : R₀.change f = R)
    (p : S.GenuinePair R L e) :
    Nonempty (Mark L S.unitLabel t 0 (R₀.change j).cells.t) ∧
    Nonempty (Mark L S.unitLabel e 1 (R₀.change j).cells.e) := by
  obtain ⟨⟨u⟩,⟨w⟩⟩ := (S.pair_iff R v z).mp p
  have x : Mark L S.unitLabel t 0 (R₀.change f).cells.t := same.symm ▸ u
  have y : Mark L S.unitLabel e 1 (R₀.change f).cells.e := same.symm ▸ w
  exact ⟨⟨(Mark.reflect (u:=R₀.cells.t) f x).change j⟩,
    ⟨(Mark.reflect (u:=R₀.cells.e) f y).change j⟩⟩

#print axioms Genuine
#print axioms genuine_iff
#print axioms GenuinePair
#print axioms pair_iff
#print axioms pair_over
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
