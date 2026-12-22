import HigherReconstruction.DiagonalCoinductionRows
import HigherReconstruction.DiagonalRightCone

/-!
# Coinduction uses the correct R-scalar action

An A-linear functional on L need not a priori be R-linear. Scalars
act by precomposition on its L input, not on the output.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable (N : ModuleR A.source)
abbrev coRows := maps (α.res L.reg) N

def scalarAt (a : R) : Chain (α.coRows N) (α.coRows N) :=
  before (α.resNat (scale L.reg a)) N

theorem scalarAt_eq (a : R) (z : (α.coRows N).X n) (e : n+q=t) (y : L.c.X q) :
    ((α.scalarAt N a).app n z).val () q t ⟨e⟩ y = z.val () q t ⟨e⟩ (a • y) := rfl

def coScalars (n : ℤ) : R →+* Module.End k ((α.coRows N).X n) where
  toFun a := (α.scalarAt N a).app n
  map_one' := by
    apply LinearMap.ext
    intro z
    apply graded_ext
    intro X q t e y
    change z.val () q t ⟨e⟩ ((1:R) • (show L.c.X q from y)) = z.val () q t ⟨e⟩ y
    rw [one_smul]
  map_zero' := by
    apply LinearMap.ext
    intro z
    apply graded_ext
    intro X q t e y
    change z.val () q t ⟨e⟩ ((0:R) • (show L.c.X q from y)) = 0
    rw [zero_smul,map_zero]
  map_add' a b := by
    apply LinearMap.ext
    intro z
    apply graded_ext
    intro X q t e y
    let y' : L.c.X q := y
    change z.val () q t ⟨e⟩ ((a+b) • y') =
      z.val () q t ⟨e⟩ (a • y') + z.val () q t ⟨e⟩ (b • y')
    rw [add_smul,map_add]
  map_mul' a b := by
    apply LinearMap.ext
    intro z
    apply graded_ext
    intro X q t e y
    let y' : L.c.X q := y
    change z.val () q t ⟨e⟩ ((a*b) • y') = z.val () q t ⟨e⟩ (b • (a • y'))
    rw [mul_comm,mul_smul]

def cochain : Cochain.{v,w} R := by
  letI (n : ℤ) : Module R ((α.coRows N).X n) := Module.compHom _ (α.coScalars N n)
  exact {
    X := (α.coRows N).X
    d n := {
      toFun := (α.coRows N).d n
      map_add' := map_add _
      map_smul' c x := (α.scalarAt N c).comm n x }
    dd := (α.coRows N).dd }

theorem co_smul (a : R) (z : (α.cochain N).X n) (e : n+q=t) (y : L.c.X q) :
    (a • z).val () q t ⟨e⟩ y = z.val () q t ⟨e⟩ (a • y) := rfl

#print axioms coScalars
#print axioms cochain
#print axioms co_smul
end Morphism
end
end HigherReconstruction.DiagonalDGA
