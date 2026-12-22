import HigherReconstruction.DiagonalSelectedGenerationField
import HigherReconstruction.DiagonalSelectedIncidence
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000

/-- Fixed padded finite lists, not arbitrary objects named "generators".
Each row knows which slots really occur. The inactive padding contributes
no coefficients or dimensions in the interpreted matrix word. -/
structure Layout (O : Type z) (N : ℕ) where
  atSlot : Fin 4 → Fin N → O
  active : Fin 4 → Finset (Fin N)
  shift : O → ℤ

namespace Layout
variable (L : Layout O N) (H : Incidence A O)

/-- Rank-one T and E at shift 0, followed by finite sums of shifts of E
and of T, respectively. This predicate is independent of any field. -/
structure Chosen (forgetShift : O → O) (e t : O) : Prop where
  t_cell : ∃ j, L.active 0 = {j} ∧ L.atSlot 0 j = t
  e_cell : ∃ j, L.active 1 = {j} ∧ L.atSlot 1 j = e
  t_zero : L.shift t = 0
  e_zero : L.shift e = 0
  by_e : ∀ i ∈ L.active 2, forgetShift (L.atSlot 2 i) = e
  by_t : ∀ i ∈ L.active 3, forgetShift (L.atSlot 3 i) = t

def Typed (i j : Fin 4) (a : Mat k A N) : Prop :=
  ∀ r s x, x ∈ (a r s).support →
    r ∈ L.active i ∧ s ∈ L.active j ∧ H.source x = L.atSlot i r ∧ H.target x = L.atSlot j s

theorem typed_change (f : k →+* h) (i j : Fin 4) (D : Mat k A N) :
    L.Typed H i j (matrixChange f D) ↔ L.Typed H i j D := by
  simp only [Typed,matrixChange_apply,matChange,row_support]

structure Diagram (D : TwoGeneration k A N) : Prop where
  t_zero : D.twist 0 = 0
  e_zero : D.twist 1 = 0
  twists : ∀ a, L.Typed H a a (D.twist a)
  unitT : L.Typed H 0 0 D.t
  unitE : L.Typed H 1 1 D.e
  tIn : L.Typed H 0 2 D.inT
  tOut : L.Typed H 2 0 D.outT
  tHom : L.Typed H 0 0 D.homT
  eIn : L.Typed H 1 3 D.inE
  eOut : L.Typed H 3 1 D.outE
  eHom : L.Typed H 1 1 D.homE

theorem diagram_change (D : TwoGeneration k A N) (f : k →+* h) :
    L.Diagram H (D.change f) ↔ L.Diagram H D := by
  constructor
  · intro p
    have zero (a : Fin 4) (q : (D.change f).twist a = 0) : D.twist a = 0 :=
      matrix_inj f (q.trans (map_zero _).symm)
    exact ⟨zero 0 p.t_zero,zero 1 p.e_zero,fun a => (L.typed_change H f ..).mp (p.twists a),
      (L.typed_change H f ..).mp p.unitT,(L.typed_change H f ..).mp p.unitE,
      (L.typed_change H f ..).mp p.tIn,(L.typed_change H f ..).mp p.tOut,
      (L.typed_change H f ..).mp p.tHom,(L.typed_change H f ..).mp p.eIn,
      (L.typed_change H f ..).mp p.eOut,(L.typed_change H f ..).mp p.eHom⟩
  · intro p
    exact ⟨by change matrixChange f (D.twist 0) = 0; rw [p.t_zero,map_zero],
      by change matrixChange f (D.twist 1) = 0; rw [p.e_zero,map_zero],
      fun a => (L.typed_change H f ..).mpr (p.twists a),
      (L.typed_change H f ..).mpr p.unitT,(L.typed_change H f ..).mpr p.unitE,
      (L.typed_change H f ..).mpr p.tIn,(L.typed_change H f ..).mpr p.tOut,
      (L.typed_change H f ..).mpr p.tHom,(L.typed_change H f ..).mpr p.eIn,
      (L.typed_change H f ..).mpr p.eOut,(L.typed_change H f ..).mpr p.eHom⟩

#print axioms typed_change
#print axioms diagram_change
end Layout
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
