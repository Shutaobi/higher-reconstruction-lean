import HigherReconstruction.DiagonalBRTVInputs
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Choose a linear section of the actual original degree-zero class map
at fixed marks. This produces real closed representatives of the
original ordinary projection. No canonical chain functor is claimed.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (cycles cls exacts)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable (S : Singularity k R)
local notation "T₀" => S.model.dg
local notation "ι" => S.coh.atModule

private theorem originalCycleSection_exists31 (a b : S.model.Obj) :
    ∃ J : (T₀).Hom a b 0 →ₗ[k] cycles ((T₀).hom a b) 0,
      (cls ((T₀).hom a b) 0).comp J = LinearMap.id :=
  Module.projective_lifting_property (cls ((T₀).hom a b) 0)
    (LinearMap.id : (T₀).Hom a b 0 →ₗ[k] (T₀).Hom a b 0)
    (exacts ((T₀).hom a b) 0).mkQ_surjective

def originalCycleSection31 (a b : S.model.Obj) :
    (T₀).Hom a b 0 →ₗ[k] cycles ((T₀).hom a b) 0 :=
  Classical.choose (originalCycleSection_exists31 S a b)

theorem originalCycleSection_cls31 (a b : S.model.Obj) (x : (T₀).Hom a b 0) :
    cls ((T₀).hom a b) 0 (originalCycleSection31 S a b x) = x :=
  LinearMap.congr_fun (Classical.choose_spec (originalCycleSection_exists31 S a b)) x

def originalProjectionCycle31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    cycles ((T₀).hom (ι M) (ι N)) 0 :=
  originalCycleSection31 S (ι M) (ι N) (S.coh.fromMap f)

theorem originalProjectionCycle_cls31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    cls ((T₀).hom (ι M) (ι N)) 0 (originalProjectionCycle31 S f) = S.coh.fromMap f :=
  originalCycleSection_cls31 S (ι M) (ι N) (S.coh.fromMap f)

theorem originalProjectionCycle_scalar31 {M N : Coh R} (c : k) (f : M.M →ₗ[R] N.M) :
    originalProjectionCycle31 S ((algebraMap k R c) • f) = c • originalProjectionCycle31 S f := by
  unfold originalProjectionCycle31
  rw [S.coh.scalar, map_smul]

#print axioms originalCycleSection_cls31
#print axioms originalProjectionCycle_cls31
#print axioms originalProjectionCycle_scalar31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
