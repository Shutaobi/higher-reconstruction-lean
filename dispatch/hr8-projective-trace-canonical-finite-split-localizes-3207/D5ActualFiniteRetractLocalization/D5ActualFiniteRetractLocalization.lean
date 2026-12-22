import D5ActualFiniteProjectiveEndTraceChoice
import D5ActualCoordinatesLocalization
import D5ActualFinitePresentedEndLocalization

/-! Localize the same finite free retract along a given exact
localization of module sections. Inclusion and projection both
retain the original read on numerators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w x
variable {R : Type u} {A : Type v} {M : Type w} {N : Type x}
  [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module A N] [IsScalarTower R A N]

structure ActualFiniteRetractLocalizedOver
    (P : ActualFiniteRetract R M) (r : M →ₗ[R] N) where
  inclusion : N →ₗ[A] (Fin P.size → A)
  projection : (Fin P.size → A) →ₗ[A] N
  split : projection.comp inclusion = LinearMap.id
  readInclusion (x : M) (k : Fin P.size) :
    inclusion (r x) k = algebraMap R A (P.inclusion x k)
  readProjection (z : Fin P.size → R) :
    projection (fun k => algebraMap R A (z k)) = r (P.projection z)

def ActualFiniteRetractLocalizedOver.toRetract
    {P : ActualFiniteRetract R M} {r : M →ₗ[R] N}
    (Q : ActualFiniteRetractLocalizedOver (A := A) P r) : ActualFiniteRetract A N :=
  ⟨P.size,Q.inclusion,Q.projection,Q.split⟩

def actualFiniteRetract_at_localization
    (S : Submonoid R) [IsLocalization S A]
    (r : M →ₗ[R] N) [IsLocalizedModule S r] (P : ActualFiniteRetract R M) :
    ActualFiniteRetractLocalizedOver (A := A) P r := by
  let C : (Fin P.size → R) →ₗ[R] (Fin P.size → A) :=
    LinearMap.compLeft (Algebra.linearMap R A) (Fin P.size)
  letI : IsLocalizedModule S C := actualCoordinates_isLocalizedModule S
  let i : N →ₗ[A] (Fin P.size → A) :=
    IsLocalizedModule.mapExtendScalars S r C A P.inclusion
  let p : (Fin P.size → A) →ₗ[A] N :=
    IsLocalizedModule.mapExtendScalars S C r A P.projection
  have hi (x : M) : i (r x) = C (P.inclusion x) :=
    IsLocalizedModule.map_apply S r C P.inclusion x
  have hp (z : Fin P.size → R) : p (C z) = r (P.projection z) :=
    IsLocalizedModule.map_apply S C r P.projection z
  refine ⟨i,p,?_,fun x k => congrFun (hi x) k,hp⟩
  have hR : (p.comp i).restrictScalars R = (LinearMap.id : N →ₗ[A] N).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext (S:=S) (f:=r) r
    apply LinearMap.ext
    intro x
    change p (i (r x)) = r x
    rw [hi, hp]
    exact congrArg r (LinearMap.congr_fun P.split x)
  apply LinearMap.ext
  intro y
  exact LinearMap.congr_fun hR y

#print axioms ActualFiniteRetractLocalizedOver.toRetract
#print axioms actualFiniteRetract_at_localization
end HigherReconstruction.D5ActualAffine
end
