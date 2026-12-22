import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.Data.Fintype.EquivFin

/-! Reindex the actual finite subcover of X.affineCover in universe zero.
Neither the affine chart objects nor the original arrows are chosen again. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable (X : Scheme.{u}) [CompactSpace X]

abbrev nativeSameFFiniteAffineSubcover : Scheme.OpenCover.{u} X :=
  X.affineCover.finiteSubcover

abbrev nativeSameFFiniteAffineSize : ℕ :=
  Fintype.card (nativeSameFFiniteAffineSubcover X).I₀

def nativeSameFFiniteAffineNumbering :
    Fin (nativeSameFFiniteAffineSize X) ≃ (nativeSameFFiniteAffineSubcover X).I₀ :=
  (Fintype.equivFin _).symm

abbrev nativeSameFFiniteAffineOrigin (a : Fin (nativeSameFFiniteAffineSize X)) : X :=
  X.affineCover.idx (Subtype.val (nativeSameFFiniteAffineNumbering X a))

abbrev nativeSameFFiniteAffineRing (a : Fin (nativeSameFFiniteAffineSize X)) : CommRingCat.{u} :=
  (X.local_affine (nativeSameFFiniteAffineOrigin X a)).choose_spec.choose

abbrev nativeSameFFiniteAffineOldIncl (a : Fin (nativeSameFFiniteAffineSize X)) :
    Spec (nativeSameFFiniteAffineRing X a) ⟶ X :=
  (nativeSameFFiniteAffineSubcover X).f (nativeSameFFiniteAffineNumbering X a)

theorem nativeSameFFiniteAffineOldIncl_reads (a : Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteAffineOldIncl X a = X.affineCover.f (nativeSameFFiniteAffineOrigin X a) :=
  rfl

theorem nativeSameFFiniteAffineOldIncl_open (a : Fin (nativeSameFFiniteAffineSize X)) :
    IsOpenImmersion (nativeSameFFiniteAffineOldIncl X a) :=
  (nativeSameFFiniteAffineSubcover X).map_prop (nativeSameFFiniteAffineNumbering X a)

#print axioms nativeSameFFiniteAffineNumbering
#print axioms nativeSameFFiniteAffineOldIncl_reads
#print axioms nativeSameFFiniteAffineOldIncl_open
end HigherReconstruction.D5ActualAffine
end
