import HigherReconstruction.HHAngularCFPaint
/-! Explicit incidence-preserving reindexing of every ordered source
labelling in the higher rows. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]

abbrev Assignment (I : Type) (s : Fin n → Source) :=
  (i : Fin n) → Fin (s i).n → I

def indexed (w : Fin n → I) : Key I := ⟨∅,1,Smith.ind w⟩

def ticketMarks : (l : List Source) → Sheet I l → List (Key I)
  | [],_ => []
  | s::l,a =>
    let p : Graph.Star.Label I s.n × Sheet I l := a
    ⟨∅,1,p.1.1.val⟩ :: ticketMarks l p.2

theorem ticketMarks_eq (l : List Source) (h : Edge.Cubic l) (a : Sheet I l) :
    ticketMarks l a = (labels l h a).map sourceKey := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [ticketMarks,Edge.labels,List.map_cons,ih h.tail]
    rfl

def inputs (s : Fin n → Source) (a : Assignment I s) :=
  List.ofFn fun i => indexed (a i)

def trace (s : Fin n → Source) (a : Assignment I s) :=
  (List.ofFn fun i => flags (s i).slots (a i)).flatten

def number (s : Fin n → Source) (a : Assignment I s) := ∏ i,copies (a i)

def counted (s : Fin n → Source) (F : List (Key I) → List (ℕ × I) → V) :=
  ∑ a : Assignment I s,number s a • F (inputs s a) (trace s a)

variable (s : Fin (n+1) → Source) (F : List (Key I) → List (ℕ × I) → V)

def place (w : Fin (s 0).n → I) (js : List (Key I)) (es : List (ℕ × I)) :=
  F (indexed w::js) (flags (s 0).slots w ++ es)

theorem counted_cons :
    counted s F =
      ∑ w : Fin (s 0).n → I,copies w • counted (s ∘ Fin.succ) (place s F w) := by
  let e := Fin.consEquiv (fun i => Fin (s i).n → I)
  rw [counted,← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [counted,Finset.smul_sum]
  apply sum_congr rfl
  intro v _
  rw [number,Fin.prod_univ_succ,inputs,List.ofFn_succ,trace,List.ofFn_succ,
    List.flatten_cons,mul_smul]
  simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem tickets_cons :
    ∑ a : Sheet I (List.ofFn s),
      F (ticketMarks _ a) (Edge.ordered _ a) =
    ∑ w : Fin (s 0).n → I,copies w •
      ∑ a : Sheet I (List.ofFn (s ∘ Fin.succ)),
        place s F w (ticketMarks _ a)
          (Edge.ordered _ a) := by
  rw [← ordered_local]
  rw [List.ofFn_succ]
  rw [sum_sheet]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  have e : Smith.ind (paint a) = a.1.val := congrArg Subtype.val (paint_mon a)
  simp only [place,indexed,e]
  rfl

theorem count_all {n : ℕ} (s : Fin n → Source)
    (F : List (Key I) → List (ℕ × I) → V) :
    ∑ a : Sheet I (List.ofFn s), F (ticketMarks _ a) (Edge.ordered _ a) =
      counted s F := by
  induction n generalizing F with
  | zero =>
    haveI : Unique (Sheet I (List.ofFn s)) := inferInstanceAs (Unique PUnit)
    rw [counted,Fintype.sum_unique,Fintype.sum_unique,number,Fin.prod_univ_zero,one_smul]
    rfl
  | succ n ih =>
    rw [tickets_cons s F,counted_cons]
    exact sum_congr rfl fun w _ => congrArg (copies w • ·) (ih (s ∘ Fin.succ) (place s F w))

#print axioms ticketMarks_eq
#print axioms counted_cons
#print axioms tickets_cons
#print axioms count_all
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
