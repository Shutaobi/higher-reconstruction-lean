import HigherReconstruction.KWTable
/-! A typed degree −1 diagonal coordinate need not be the actual
identity. The two selected singleton cells must use their actual units.
This choice is field-independent, as checked below. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
namespace ActiveRows

theorem atom_change {F : Type*} [Field F] (f : k →+* F)
    (r s : Fin N) (a : A) : matrixChange f (atom r s a) = atom r s a := by
  funext i j
  change rowChange f A (atom r s a i j) = atom r s a i j
  by_cases er : r = i <;> by_cases es : s = j <;> simp [atom,er,es,row_single]

variable {L : Layout O N} {H : Incidence A O}
    {i j : Fin 4} {unit : O → A} {o : O} {u : Mat k A N}

structure Mark (L : Layout O N) (unit : O → A) (o : O) (i : Fin 4)
    (u : Mat k A N) where
  r : Fin N
  singleton : L.active i = {r}
  object : L.atSlot i r = o
  diagonal : u = atom r r (unit o)

namespace Mark
variable (U : Mark L unit o i u)
def change {F : Type*} [Field F] (f : k →+* F) : Mark L unit o i (matrixChange f u) where
  r := U.r
  singleton := U.singleton
  object := U.object
  diagonal := (congrArg (matrixChange f) U.diagonal).trans (atom_change f U.r U.r (unit o))

def reflect {F : Type*} [Field F] (f : k →+* F)
    (V : Mark L unit o i (matrixChange f u)) : Mark L unit o i u where
  r := V.r
  singleton := V.singleton
  object := V.object
  diagonal := matrix_inj f (V.diagonal.trans (atom_change f V.r V.r (unit o)).symm)

def key (typed : L.Typed H i i u) : Letter L H where
  i := i
  j := i
  r := U.r
  s := U.r
  a := unit o
  ok := typed U.r U.r (unit o) (by
    have hd := congrFun (congrFun U.diagonal U.r) U.r
    rw [hd]
    simp [atom])

theorem identified (typed : L.Typed H i i u) :
    emit L H i i u = Finsupp.single (U.key typed) 1 := by
  exact (congrArg (emit L H i i) U.diagonal).trans (emit_atom (U.key typed).ok)

#print axioms change
#print axioms reflect
#print axioms key
#print axioms identified
end Mark

namespace MapRows
variable {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj} {D : FourBases M X}
    {g : A → ℤ} {m : Ops k A} {δ : Fin 4 → Mat k A N}
    (R : MapRows (L:=L) (H:=H) m δ D g)

structure Carries (U : Mark L unit o i u) (typed : L.Typed H i i u) where
  idx : D.index i i 0
  basis : D.basis i i 0 idx = M.dg.id (X i)
  strict : R.F [U.key typed] = Finsupp.single (D.addr i i 0 idx) 1

def readAt {x y h : Mat k A N} (tx : L.Typed H i j x) (ty : L.Typed H j i y)
    (th : L.Typed H i i h) (tu : L.Typed H i i u)
    (gx : IsGrade g (fun _ => 0) (fun _ => 0) (-1) x)
    (gy : IsGrade g (fun _ => 0) (fun _ => 0) (-1) y)
    (U : Mark L unit o i u) (f : R.Carries U tu) :
    R.render.At i j m (δ i) (δ j) x y h u where
  srcP := emit L H i j
  srcI := emit L H j i
  srcE := emit L H i i
  dx := one m δ R.higher tx
  dy := one m δ R.higher ty
  dh := one m δ R.higher th
  multiply := two m δ R.higher tx ty
  sourceUnit := U.key tu
  targetUnit := f.idx
  diagUnit := U.identified tu
  strict := f.strict.trans ((D.put_basis i i 0 f.idx).symm.trans
    (congrArg (D.put i i 0) f.basis))
  unitIndex := f.basis
  unaryP := R.placed tx gx
  unaryI := R.placed ty gy

#print axioms Carries
#print axioms readAt
end MapRows
#print axioms atom_change
#print axioms Mark
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
