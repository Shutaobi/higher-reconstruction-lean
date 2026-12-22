import HigherReconstruction.HHAngularCFPacket
/-! One representative per edge set, one term per binding of colours.
Repetitions of a colour are already accounted for by its factorial,
so the finite enumeration below contains no occurrence permutations. -/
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

variable (P : Palette k I) (o : Weight.Labels I)

abbrev Index (a : Profile b I) (m : ℕ) :=
  {t : Top b m × Colour b m I // binds (frame t.1) t.2 a}

def term (a : Profile b I) (m : ℕ) (t : Index a m) : Decorated P b m :=
  decorate P o (frame t.val.1) t.val.2 a

theorem term_inj (a : Profile b I) (m : ℕ) : Function.Injective (term P o a m) := by
  intro s t e
  have h := decorated_inj P o a e
  exact Subtype.ext (Prod.ext (unique_frame h.1) h.2)

def shape (j : Fin (b+1) → Key I) (m : ℕ) (t : Index (profile j) m) : Atom P j m :=
  ⟨term P o _ m t,(binding P o _ _ _ j).mpr t.property⟩

def rows (j : Fin (b+1) → Key I) (m : ℕ) : List (Atom P j m) :=
  univ.toList.map (shape P o j m)

def unbound (a : Profile b I) (m : ℕ) : List (Decorated P b m) :=
  univ.toList.map (term P o a m)

theorem rows_val (j : Fin (b+1) → Key I) (m : ℕ) :
    (rows P o j m).map Subtype.val = unbound P o (profile j) m := by
  rw [rows,List.map_map]
  rfl

theorem rows_unique (j : Fin (b+1) → Key I) (m : ℕ) :
    ((rows P o j m).map Subtype.val).Nodup := by
  rw [rows_val,unbound]
  exact (nodup_toList _).map (term_inj P o _ _)

theorem exhaust (j : Fin (b+1) → Key I) (G : Decorated P b m) :
    G ∈ (rows P o j m).map Subtype.val ↔
      ∃ (s : Top b m) (c : Colour b m I), binds (frame s) c (profile j) ∧
        G = decorate P o (frame s) c (profile j) := by
  rw [rows_val,unbound,List.mem_map]
  constructor
  · rintro ⟨t,_,e⟩
    exact ⟨t.val.1,t.val.2,t.property,e.symm⟩
  · rintro ⟨s,c,h,e⟩
    exact ⟨⟨(s,c),h⟩,mem_toList.mpr (mem_univ _),e.symm⟩

def schedule : Schedule P where
  rows := rows P o
  stable := by
    intro b j j' hs he m
    have e : profile j = profile j' := funext fun i => Prod.ext (hs i) (he i)
    rw [rows_val,rows_val,e]

variable [LinearOrder K] (j : Fin (b+1) → Key I) (w : Fin m → E P) (μ : Measure K k b m)

/-- The direct expansion of (9): ordered forms and coordinates of the
chart, the original τ crossings (including integer degrees), followed
by multiplication after the remaining dual variables are removed. -/
def contribution (s : Top b m) (c : Colour b m I) : Exterior k I :=
  let G := frame s
  let coeff := μ.weight G * ((Fintype.card (Choices G c):k) *
    Weight.χ k (eulerMove o (profile j) + exponent G c (exactDegree P j w)))
  let flags := fun t => (arrival G t).map fun e => (flag (c e)).hit k
  coeff • Laurent.wedge P flags (vertices b m) (sample o j w)

def integral : Exterior k I :=
  ∑ t : Index (profile j) m, contribution P o j w μ t.val.1 t.val.2

theorem packet (t : Index (profile j) m) :
    ((term P o (profile j) m t).packet μ).apply P (signs P w) (sample o j w) =
      contribution P o j w μ t.val.1 t.val.2 := by
  let G := frame t.val.1
  let c := t.val.2
  change (μ.weight G * prefactor P o G c (profile j) (signs P w)) • _ = _
  rw [prefactor_eq P o G c j w t.property]
  rfl

theorem expansion :
    mixed o j w μ ((schedule P o).rows j m) = integral P o j w μ := by
  change mixed o j w μ (rows P o j m) = _
  rw [mixed,rows_val,evaluate,Laurent.combine,unbound,List.map_map,List.map_map,
    Finset.sum_map_toList]
  apply sum_congr rfl
  exact fun t _ => packet P o j w μ t

#print axioms term_inj
#print axioms rows_unique
#print axioms exhaust
#print axioms schedule
#print axioms packet
#print axioms expansion
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
