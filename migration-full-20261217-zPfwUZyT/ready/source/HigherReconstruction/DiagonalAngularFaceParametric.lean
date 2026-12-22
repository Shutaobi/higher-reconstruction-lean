import HigherReconstruction.DiagonalAngularFaceStarRank
import HigherReconstruction.DiagonalAngularFaceDegree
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

namespace ParametricFace
open FaceCensus
open Motion.Stokes.Configuration

structure RealFace (G : Codim b m) where
  aerials : Finset (Fin (b+1))
  grounds : Finset (Fin m)
  before : ℕ
  interval : ∀ i : Fin m, i ∈ grounds ↔ before ≤ i.val ∧ i.val < before + grounds.card
  prefix_bound : before + grounds.card ≤ m
  nontrivial : 2 ≤ 2*aerials.card + grounds.card
  quotient_nontrivial : 2 ≤ 2*(b+1-aerials.card)+(m-grounds.card+1)

namespace RealFace
variable {G : Codim b m} (F : RealFace G)

def innerdim := 2*F.aerials.card+F.grounds.card-2
def outerdim := 2*(b+1-F.aerials.card)+(m-F.grounds.card+1)-2
def exponent : ℤ := (F.before:ℤ)*F.grounds.card+F.before+F.grounds.card
def inner := internal G F.aerials F.grounds

theorem dimension : F.innerdim + F.outerdim = G.arcs.card := by
  have r : F.aerials.card ≤ b+1 := by simpa using F.aerials.card_le_univ
  have s : F.grounds.card ≤ m := by simpa using F.grounds.card_le_univ
  have h := G.card
  rw [Angle.dimension] at h
  have q := F.nontrivial
  have w := F.quotient_nontrivial
  unfold innerdim outerdim
  omega

def escapes (i : G.arcs) : Prop :=
  i.val.1 ∈ F.aerials ∧ ¬ inside F.aerials F.grounds i.val.2

def contracted (i : G.arcs) : Fin (b+1) × Option (Vertex b m) :=
  (i.val.1,if inside F.aerials F.grounds i.val.2 then none else some i.val.2)

def parallel (i j : G.arcs) : Prop :=
  i.val.1 ∉ F.aerials ∧ j.val.1 ∉ F.aerials ∧ F.contracted i = F.contracted j

def Clean : Prop :=
  F.inner.card = F.innerdim ∧
    (∀ i : G.arcs, ¬ F.escapes i) ∧
    (∀ i j : G.arcs, F.parallel i j → i = j)

variable [LinearOrder K]

/- Geometry port only for this selected arc set and this one CF face.
The columns are labeled by inner/outer tangent axes of the product.
No integration equality or combined Stokes row is asserted here. -/
structure Local where
  X : Type z
  integrate : (X → K) → K
  zero_integral : integrate 0 = 0
  rows : X → Matrix G.arcs G.arcs K
  column : G.arcs → Bool
  count : Fintype.card {j // column j = true} = F.innerdim
  separated : ∀ x (i j : G.arcs),
    decide (i.val.1 ∈ F.aerials ∧ inside F.aerials F.grounds i.val.2) ≠ column j →
      rows x i j = 0
  real_source_zero : ∀ x (i j : G.arcs), F.escapes i → rows x i j = 0
  same_pair : ∀ x (i j c : G.arcs), F.parallel i j → rows x i c = rows x j c

namespace Local
variable {F}
variable (V : F.Local (K:=K))

def value (A : Analytic K k) : k :=
  A.scalar ((koszulSign K F.exponent * V.integrate (fun x => (V.rows x).det)) /
    A.τ ^ G.arcs.card)

omit [CharZero k] in
theorem zero_of_dirty (A : Analytic K k) (bad : ¬ F.Clean) :
    V.value A = 0 := by
  have z (x : V.X) : (V.rows x).det = 0 := by
    by_cases h : F.inner.card = F.innerdim
    · by_cases u : ∃ i : G.arcs, F.escapes i
      · obtain ⟨i,hi⟩ := u
        exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => V.real_source_zero x i j hi)
      · have ne : ¬ ∀ i j : G.arcs, F.parallel i j → i = j :=
          fun p => bad ⟨h,fun i hi => u ⟨i,hi⟩,p⟩
        have e : ∃ i j : G.arcs, F.parallel i j ∧ i ≠ j := by push_neg at ne; exact ne
        obtain ⟨i,j,p,ne⟩ := e
        exact Matrix.det_zero_of_row_eq ne (funext fun c => V.same_pair x i j c p)
    · apply actual_degree_vanish G F.aerials F.grounds (V.rows x) V.column _ (V.separated x)
      rw [V.count]
      exact h
  have z' : (fun x => (V.rows x).det) = 0 := funext z
  rw [value,z',V.zero_integral,mul_zero,zero_div,map_zero]

#print axioms dimension
#print axioms zero_of_dirty
end Local
end RealFace
end ParametricFace

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

