import HigherReconstruction.KVMatrix
/-! Construct the target dictionary for the two return homotopies
directly on the four actual objects. No independent differential,
composition, or projected correction equation is taken as input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w a
variable {k : Type u} [Field k] {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj}
variable {A : Type w} {B : Type a} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4700

def four (M : Category.{u,u,v} k) (T E Y Z : M.Obj) : Fin 4 → M.Obj :=
  fun i => if i = 0 then T else if i = 1 then E else if i = 2 then Y else Z

namespace FourBases
variable (D : FourBases M X)

def supported (i j : Fin 4) (n : ℤ) (v : Letters k D.Key) : Prop :=
  ∀ a ∈ v.support, a.1 = (i,j,n)

theorem put_read {i j : Fin 4} {n : ℤ} {v : Letters k D.Key}
    (h : D.supported i j n v) : D.put i j n (D.read i j n v) = v := by
  have range : ∀ a : D.Key, a.1 = (i,j,n) → a ∈ Set.range (D.addr i j n) := by
    rintro ⟨s,t⟩ hs
    change s = (i,j,n) at hs
    subst s
    exact ⟨t,rfl⟩
  simp only [put,read,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,Finsupp.lmapDomain_apply]
  ext a
  by_cases ha : a ∈ Set.range (D.addr i j n)
  · obtain ⟨b,rfl⟩ := ha
    exact Finsupp.mapDomain_apply (D.addr i j n).injective _ b
  · rw [Finsupp.mapDomain_notin_range _ _ ha]
    exact (Finsupp.notMem_support_iff.mp (fun e => ha (range a (h a e)))).symm

structure Rendered (B : Type a) where
  g : B → ℤ
  src : Ops k B
  F : List B → Letters k D.Key
  chain : CoalChain g D.g src D.raw F

namespace Rendered
variable {D : FourBases M X} (Z : D.Rendered B)

def rectifier : Rectifier k B D.Key where
  g := Z.g
  j := D.g
  source := Z.src
  target := D.raw
  F := Z.F
  chain := Z.chain

def corner (i j : Fin 4) : RawCorner Z.rectifier M (X i) (X j) where
  putP := D.put i j 0
  putI := D.put j i 0
  readP := D.read i j 1
  readI := D.read j i 1
  readE := D.read i i 0
  readH := D.read i i (-1)
  dP := by
    intro p
    change D.read i j (0+1) (unary D.raw (D.put i j 0 p)) = _
    rw [D.differential,map_neg,D.read_put]
  dI := by
    intro b
    change D.read j i (0+1) (unary D.raw (D.put j i 0 b)) = _
    rw [D.differential,map_neg,D.read_put]
  dE := by
    intro v
    change D.read i i (-1+1) (unary D.raw v) = _
    exact D.differential_read i i (-1) v
  mul := by
    intro p b
    change D.read i i (0+0) (Rectifier.pair D.raw (D.put i j 0 p) (D.put j i 0 b)) = _
    rw [D.product,map_smul,D.read_put]
    rfl

/-- What the chosen source realization and its Taylor rows have to mark.
On the target we require just the two unary support checks and the
choice of unit index. We do not specify any lifts P,I, target products,
or degree −1 homotopy. -/
structure At (i j : Fin 4) (m : Ops k A) (δ ε x y h u : Mat k A N) where
  srcP : Mat k A N →ₗ[k] Letters k B
  srcI : Mat k A N →ₗ[k] Letters k B
  srcE : Mat k A N →ₗ[k] Letters k B
  dx : unary Z.src (srcP x) = srcP (diff m δ ε x)
  dy : unary Z.src (srcI y) = srcI (diff m ε δ y)
  dh : unary Z.src (srcE h) = srcE (diff m δ δ h)
  multiply : Rectifier.pair Z.src (srcP x) (srcI y) = srcE (comp m δ ε δ x y)
  sourceUnit : B
  targetUnit : D.index i i 0
  diagUnit : srcE u = Finsupp.single sourceUnit 1
  strict : Z.F [sourceUnit] = D.put i i 0 (M.dg.id (X i))
  unitIndex : D.basis i i 0 targetUnit = M.dg.id (X i)
  unaryP : D.supported i j 0 (unary Z.F (srcP x))
  unaryI : D.supported j i 0 (unary Z.F (srcI y))

namespace At
variable {Z : D.Rendered B} {i j : Fin 4} {m : Ops k A} {δ ε x y h u : Mat k A N}
    (R : Z.At i j m δ ε x y h u)

def signed : SignedRetract Z.rectifier M (X i) (X j) m δ ε x y h u where
  raw := Z.corner i j
  srcP := R.srcP
  srcI := R.srcI
  srcE := R.srcE
  dx := R.dx
  dy := R.dy
  dh := R.dh
  multiply := R.multiply
  sourceUnit := R.sourceUnit
  targetUnit := D.addr i i 0 R.targetUnit
  diagUnit := R.diagUnit
  strict := R.strict.trans (R.unitIndex ▸ D.put_basis i i 0 R.targetUnit)
  actualUnit := by
    change D.read i i 0 (Finsupp.single (D.addr i i 0 R.targetUnit) 1) = _
    rw [← D.put_basis,D.read_put,R.unitIndex]
  P := D.read i j 0 (unary Z.F (R.srcP x))
  I := D.read j i 0 (unary Z.F (R.srcI y))
  Fp := (D.put_read R.unaryP).symm
  Fi := (D.put_read R.unaryI).symm

include R in
theorem target_ne : M.dg.id (X i) ≠ 0 := by
  rw [← R.unitIndex]
  exact (D.basis i i 0).ne_zero R.targetUnit

#print axioms signed
#print axioms target_ne
end At
#print axioms rectifier
#print axioms corner
#print axioms At
end Rendered
#print axioms Rendered
#print axioms supported
#print axioms put_read
end FourBases
#print axioms four
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
