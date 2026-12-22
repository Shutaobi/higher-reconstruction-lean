import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom

/-! Both literal components of the differential descend separately
to the actual CW module direct limit. The already verified total
differential is their sum, on all native bounded objects. This
does not assert exterior Leibniz. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageChain)
open BoundedSingularHom (Limit rise j differential differential_j)
open BoundedSingularInternal (internalLinear)
open BoundedSingularExterior (exteriorLinear)
open BoundedSingularInternalTransition (transition_internal_square)
open BoundedSingularExteriorTransition (transition_exterior_square)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem omegaInternalFull_natural31 (A B : BoundedCoh R) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (internalLinear k (A:=A) (B:=B) q t).comp (rise k A B q s t h) =
      (rise k A B (q+1) s t h).comp (internalLinear k (A:=A) (B:=B) q s) :=
  GenericDiagram.natural_iterates k
    (fun n => (stageChain k A B n).app q) (fun n => (stageChain k A B n).app (q+1))
    (fun n => internalLinear k (A:=A) (B:=B) q n)
    (fun n => LinearMap.ext fun x => transition_internal_square k (A:=A) (B:=B) q n x) s t h

def omegaInternalFull31 (A B : BoundedCoh R) (q : ℤ) : Limit k A B q →ₗ[k] Limit k A B (q+1) :=
  Module.DirectLimit.map (fun n => internalLinear k (A:=A) (B:=B) q n)
    (omegaInternalFull_natural31 k A B q)

theorem omegaInternalFull_j31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) (x : Carrier k A B t q) :
    omegaInternalFull31 k A B q (j k A B q t x) =
      j k A B (q+1) t (internalLinear k (A:=A) (B:=B) q t x) :=
  Module.DirectLimit.map_apply_of (fun n => internalLinear k (A:=A) (B:=B) q n)
    (omegaInternalFull_natural31 k A B q) x

theorem omegaExteriorFull_natural31 (A B : BoundedCoh R) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (exteriorLinear k (A:=A) (B:=B) q t).comp (rise k A B q s t h) =
      (rise k A B (q+1) s t h).comp (exteriorLinear k (A:=A) (B:=B) q s) :=
  GenericDiagram.natural_iterates k
    (fun n => (stageChain k A B n).app q) (fun n => (stageChain k A B n).app (q+1))
    (fun n => exteriorLinear k (A:=A) (B:=B) q n)
    (fun n => LinearMap.ext fun x => transition_exterior_square k (A:=A) (B:=B) q n x) s t h

def omegaExteriorFull31 (A B : BoundedCoh R) (q : ℤ) : Limit k A B q →ₗ[k] Limit k A B (q+1) :=
  Module.DirectLimit.map (fun n => exteriorLinear k (A:=A) (B:=B) q n)
    (omegaExteriorFull_natural31 k A B q)

theorem omegaExteriorFull_j31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) (x : Carrier k A B t q) :
    omegaExteriorFull31 k A B q (j k A B q t x) =
      j k A B (q+1) t (exteriorLinear k (A:=A) (B:=B) q t x) :=
  Module.DirectLimit.map_apply_of (fun n => exteriorLinear k (A:=A) (B:=B) q n)
    (omegaExteriorFull_natural31 k A B q) x

theorem omegaFull_d_eq_parts31 (A B : BoundedCoh R) (q : ℤ) :
    differential k A B q = omegaInternalFull31 k A B q + omegaExteriorFull31 k A B q := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro x
  change differential k A B q (j k A B q t x) =
    omegaInternalFull31 k A B q (j k A B q t x) + omegaExteriorFull31 k A B q (j k A B q t x)
  rw [differential_j,omegaInternalFull_j31,omegaExteriorFull_j31,← map_add]
  change j k A B (q+1) t ((internalLinear k (A:=A) (B:=B) q t +
    exteriorLinear k (A:=A) (B:=B) q t) x) = _
  rw [LinearMap.add_apply]

#print axioms omegaInternalFull_natural31
#print axioms omegaInternalFull_j31
#print axioms omegaExteriorFull_natural31
#print axioms omegaExteriorFull_j31
#print axioms omegaFull_d_eq_parts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
