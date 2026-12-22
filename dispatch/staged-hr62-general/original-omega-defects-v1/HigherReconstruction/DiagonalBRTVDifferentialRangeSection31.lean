import HigherReconstruction.DiagonalTowerComplex
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The actual image of a cochain differential has a linear section over the
ground field. This only lifts elements already proved to be boundaries. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v
variable {k : Type u} [Field k] (C : Cochain.{u,v} k) (n : ℤ)

private theorem d_rangeRestrict_surjective31 : Function.Surjective (C.d n).rangeRestrict := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩

private theorem differentialRangeSection_exists31 :
    ∃ J : LinearMap.range (C.d n) →ₗ[k] C.X n,
      (C.d n).rangeRestrict.comp J = LinearMap.id :=
  Module.projective_lifting_property (C.d n).rangeRestrict
    (LinearMap.id : LinearMap.range (C.d n) →ₗ[k] LinearMap.range (C.d n))
    (d_rangeRestrict_surjective31 C n)

def differentialRangeSection31 : LinearMap.range (C.d n) →ₗ[k] C.X n :=
  Classical.choose (differentialRangeSection_exists31 C n)

theorem differentialRangeSection_d31 (x : LinearMap.range (C.d n)) :
    C.d n (differentialRangeSection31 C n x) = x.val :=
  congrArg Subtype.val
    (LinearMap.congr_fun (Classical.choose_spec (differentialRangeSection_exists31 C n)) x)

#print axioms differentialRangeSection_d31
end HigherReconstruction.DiagonalTower
end
