import HigherReconstruction.OddRoofPolyJet
/-! A completed polynomial interval for actual Laurent polyvectors.
Both equations are on *all* exterior coordinates and all powers of the
interval variable. The ordered exterior basis is fixed along a zigzag.
We consume the resulting paths here, not a general Jacobi theorem. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


abbrev Labels (I : Type*) := Option I ↪ ℕ
abbrev order (z : Labels I) (i j : Option I) : Prop := z i < z j

variable [Fintype I] [DecidableEq I]

def half (z : Labels I) (p q : Poly k I) (s : Finset (Option I)) : La k I :=
  ∑ i, wedge (order z) (fun a => applyCoordinate i (p a)) (contract (order z) i q) s

def Point (z : Labels I) (W : ℕ) (p : Poly k I) : Prop :=
  Grade 1 p ∧ Tail W 1 p ∧ ∀ s, half z p p s = 0

structure Step (z : Labels I) (W : ℕ) (G F : Poly k I) where
  p : ℕ → Poly k I
  q : ℕ → Poly k I
  closed : Time W 1 p
  field : Time W 0 q
  master : ∀ n s, ∑ u ∈ antidiagonal n, half z (p u.2) (p u.1) s = 0
  gauge : ∀ n s, ((n+1 : ℕ) : k) • p (n+1) s =
    ∑ u ∈ antidiagonal n, schoutenEvenOdd (order z) (p u.2) (q u.1) s
  initial : p 0 = G
  final : AtOne W p F

def Connected (z : Labels I) (W : ℕ) : Poly k I → Poly k I → Prop :=
  Relation.EqvGen (fun G F => Nonempty (Step z W G F))

variable {z : Labels I} {W : ℕ} {G F : Poly k I}

theorem Step.start (r : Step z W G F) : Point z W G := by
  rw [← r.initial]
  refine ⟨r.closed.degree 0,r.closed.positive 0,fun s => ?_⟩
  simpa using r.master 0 s

def Step.scalar (r : Step z W G F) (hW : 1 < W) : ScalarGauge W (H G) (H F) where
  ord := order z
  dec := fun _ _ => inferInstance
  p := r.p
  q := r.q
  v := fun t => H (r.p t)
  b := fun t => B (r.q t)
  a := fun t j => A j (r.q t)
  d := fun n => (tangent_jet hW r.field n).choose
  cut := fun n => (at_jet hW r.closed r.final n).choose
  even := fun t => (r.closed.degree t).singleton
  p0 := fun t => (r.closed.degree t).head
  qa := fun t => (r.field.degree t).vector
  qb := fun t => (r.field.degree t).euler
  gauge := fun n => r.gauge n ∅
  aw := fun t j _ h => lt_of_lt_of_le (by decide) ((r.field.positive t).vector j h)
  bw := fun t _ h => lt_of_lt_of_le (by decide) ((r.field.positive t).euler h)
  apoly := fun n t ht => ((tangent_jet hW r.field n).choose_spec t ht).1
  bpoly := fun n t ht => ((tangent_jet hW r.field n).choose_spec t ht).2
  vpoly := fun n => (at_jet hW r.closed r.final n).choose_spec.1
  zero := congrArg H r.initial
  one := fun n => (at_jet hW r.closed r.final n).choose_spec.2

theorem Connected.scalar (hW : 1 < W) (r : Connected z W G F) :
    ScalarJoined W (H G) (H F) := by
  induction r with
  | rel a b e => exact .rel _ _ ⟨e.some.scalar hW⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ f g => exact .trans _ _ _ f g

theorem Connected.contact [CharZero k] (hW : 1 < W) (r : Connected z W G F) :
    Polar.Contact (H G) (H F) :=
  component_contact hW (r.scalar hW)

#print axioms Step.start
#print axioms Step.scalar
#print axioms Connected.scalar
#print axioms Connected.contact
end HigherReconstruction.OddRoof.DiscChart.Weight
