import HigherReconstruction.DiagonalTowerComplex
import HigherReconstruction.DiagonalBRTVCoh

/-!
# Literal bounded coherent cochain complexes over the fixed ring

This is the source object before either dg localization. It keeps the
ordinary R-linear complex and its actual finitely generated modules,
not an arbitrarily supplied object in a chosen singularity category.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV

open DiagonalTower (Cochain)

universe u
variable {R : Type u} [CommRing R]

structure BoundedCoh (R : Type u) [CommRing R] where
  cochain : Cochain.{u,u} R
  finiteTerm : ∀ i, Module.Finite R (cochain.X i)
  lower : ℤ
  upper : ℤ
  outside : ∀ i, i < lower ∨ upper < i → Subsingleton (cochain.X i)

namespace BoundedCoh

/-- The actual individual coherent module of the complex, preserving
the same module and additive structures used by its differential. -/
def term (A : BoundedCoh R) (i : ℤ) : Coh R where
  M := A.cochain.X i
  finite := A.finiteTerm i

theorem term_carrier (A : BoundedCoh R) (i : ℤ) : (A.term i).M = A.cochain.X i := rfl

theorem outside_zero (A : BoundedCoh R) (i : ℤ)
    (h : i < A.lower ∨ A.upper < i) (x : A.cochain.X i) : x = 0 :=
  @Subsingleton.elim (A.cochain.X i) (A.outside i h) x 0

#print axioms term_carrier
#print axioms outside_zero

end BoundedCoh
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
