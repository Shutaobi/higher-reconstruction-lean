import HigherReconstruction.HHPeriodFiniteCut
import HigherReconstruction.HHBarCutCohomology

/-!
# §4: explicit dg enhancements of the graded Hom categories

The differential and the graded pieces of every Hom complex are actual
linear data. With first-a-then-b notation for b ∘ a the Leibniz sign
depends on the degree of b. The cohomology groups below are literal
cycles modulo boundaries. A presentation of H* must respect units and
products on representatives, not just dimensions.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

structure Chains (k : Type u) [Field k] (O : Type v) where
  raw : Cat.{u} O
  [lin : Enriched k raw]
  d (X Y : O) : raw.Hom X Y →ₗ[k] raw.Hom X Y
  internal (X Y : O) : DirectSum.IsInternal (raw.space k X Y)
  zero {X Y : O} (a : raw.Hom X Y) : d X Y (d X Y a) = 0
  shift {X Y : O} {i : ℤ} {a : raw.Hom X Y} :
    a ∈ raw.W X Y i → d X Y a ∈ raw.W X Y (i+1)
  unit (X : O) : d X X (raw.one X) = 0
  leibniz {X Y Z : O} {i : ℤ} (a : raw.Hom X Y) (b : raw.Hom Y Z) :
    b ∈ raw.W Y Z i → d X Z (raw.mul a b) =
      raw.mul a (d Y Z b) + koszulSign k i • raw.mul (d X Y a) b

attribute [instance] Chains.lin

namespace Chains
variable (B : Chains k O) {X Y Z : O}

abbrev Cy (X Y : O) (i : ℤ) := At.cycles (B.raw.space k X Y) (B.d X Y) i
abbrev H (X Y : O) (i : ℤ) := At.H (B.raw.space k X Y) (B.d X Y) i

def cls (X Y : O) (i : ℤ) : B.Cy X Y i →ₗ[k] B.H X Y i :=
  (At.boundaries (B.raw.space k X Y) (B.d X Y) i).mkQ

def one (X : O) : B.Cy X X 0 := ⟨B.raw.one X,B.raw.one_mem X,B.unit X⟩

def mul {i j : ℤ} (a : B.Cy X Y i) (b : B.Cy Y Z j) : B.Cy X Z (i+j) := by
  have ha : a.val ∈ B.raw.W X Y i := a.property.1
  have hb : b.val ∈ B.raw.W Y Z j := b.property.1
  refine ⟨B.raw.mul a.val b.val,B.raw.mul_mem ha hb,?_⟩
  change B.d X Z (B.raw.mul a.val b.val) = 0
  have da : B.d X Y a.val = 0 := a.property.2
  have db : B.d Y Z b.val = 0 := b.property.2
  rw [B.leibniz _ _ hb,da,db,B.raw.mul_zero,B.raw.zero_mul,smul_zero,add_zero]

def full (P : O → Prop) : Chains k (Subtype P) where
  raw := B.raw.full P
  d X Y := B.d X.val Y.val
  internal X Y := B.internal X.val Y.val
  zero a := B.zero a
  shift h := B.shift h
  unit X := B.unit X.val
  leibniz a b h := B.leibniz a b h

end Chains

structure DG (k : Type u) [Field k] {O : Type v} (C : Cat.{u} O) [Enriched k C] where
  chain : Chains k O
  cohom (X Y : O) (i : ℤ) : chain.H X Y i ≃ₗ[k] C.space k X Y i
  one (X : O) : (cohom X X 0 (chain.cls X X 0 (chain.one X))).val = C.one X
  mul {X Y Z : O} {i j : ℤ} (a : chain.Cy X Y i) (b : chain.Cy Y Z j) :
    (cohom X Z (i+j) (chain.cls X Z (i+j) (chain.mul a b))).val =
      C.mul (cohom X Y i (chain.cls X Y i a)).val (cohom Y Z j (chain.cls Y Z j b)).val

namespace DG
variable (B : DG k C)

def full (P : O → Prop) : DG k (C.full P) where
  chain := B.chain.full P
  cohom X Y := B.cohom X.val Y.val
  one X := B.one X.val
  mul a b := B.mul a b

theorem finiteEnd (X : O) :
    C.FiniteEnd k X ↔ FiniteDimensional k (B.chain.H X X 0) := by
  unfold FiniteEnd
  constructor
  · intro h
    exact FiniteDimensional.of_injective (B.cohom X X 0).toLinearMap (B.cohom X X 0).injective
  · intro h
    exact FiniteDimensional.of_injective (B.cohom X X 0).symm.toLinearMap
      (B.cohom X X 0).symm.injective

end DG
end Cat

end HigherReconstruction.Periodic
