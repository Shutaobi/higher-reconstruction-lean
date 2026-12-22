import HigherReconstruction.DiagonalGroundSupply
import HigherReconstruction.DiagonalCobarResolution

/-! # K-injective resolutions over k and over quasi-isomorphic dg algebras -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type w} [CommRing R]
variable (A : Algebra.{u,max u v} k)

def fieldResolution (M : ModuleR A.source) : Resolution M :=
  Cobar.fromSupply (Ground.supply A) M

namespace Morphism
variable {A} {L : Algebra.{w,max u v} R} {φ : k →+* R}
variable (α : Morphism φ A L)

def coResolution (h : Quasi α.f) (M : ModuleR L.source) : Resolution M :=
  let U := fieldResolution A (α.res M)
  { J := α.coind U.J
    unit := α.derivedUnit U
    iso := α.derivedUnit_quasi U h
    localizes := α.coind_injective _ U.localizes }

#print axioms fieldResolution
#print axioms coResolution
#check fieldResolution
#check coResolution
end Morphism
end
end HigherReconstruction.DiagonalDGA
