import HigherReconstruction.DiagonalBRTVCWOmegaTargetShiftTransition31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom

/-! The signed degree +1 target unshift on the same full singular
Yoneda colimit. The actual stage injection equation pins the lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularHom (Limit rise j differential differential_j)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (A B : BoundedCoh R)

theorem shiftTarget_natural31 (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (shiftTargetLinear31 k A B q t).comp (rise k A (shiftOne31 B) q s t h) =
      (rise k A B (q+1) s t h).comp (shiftTargetLinear31 k A B q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=A) (B:=shiftOne31 B) q n)
    (fun n => transitionLinear k (A:=A) (B:=B) (q+1) n)
    (shiftTargetLinear31 k A B q)
    (fun n => LinearMap.ext fun a => (shiftTarget_transition31 k q n a).symm)
    s t h

def shiftTargetFull31 (q : ℤ) : Limit k A (shiftOne31 B) q →ₗ[k] Limit k A B (q+1) :=
  Module.DirectLimit.map (shiftTargetLinear31 k A B q) (shiftTarget_natural31 k A B q)

theorem shiftTargetFull_j31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    shiftTargetFull31 k A B q (j k A (shiftOne31 B) q t a) =
      j k A B (q+1) t (shiftTargetLinear31 k A B q t a) :=
  Module.DirectLimit.map_apply_of (shiftTargetLinear31 k A B q) (shiftTarget_natural31 k A B q) a

theorem shiftTargetFull_d31 (q : ℤ) (x : Limit k A (shiftOne31 B) q) :
    differential k A B (q+1) (shiftTargetFull31 k A B q x) =
      -(shiftTargetFull31 k A B (q+1) (differential k A (shiftOne31 B) q x)) := by
  have h :
      (differential k A B (q+1)).comp (shiftTargetFull31 k A B q) =
        -((shiftTargetFull31 k A B (q+1)).comp (differential k A (shiftOne31 B) q)) := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change differential k A B (q+1) (shiftTargetFull31 k A B q (j k A (shiftOne31 B) q t a)) =
      -(shiftTargetFull31 k A B (q+1) (differential k A (shiftOne31 B) q (j k A (shiftOne31 B) q t a)))
    rw [shiftTargetFull_j31, differential_j, differential_j, shiftTargetFull_j31]
    change j k A B ((q+1)+1) t
        (stageDifferential k (A:=A) (B:=B) (q+1) t (shiftTargetLinear31 k A B q t a)) =
      -(j k A B ((q+1)+1) t
        (shiftTargetLinear31 k A B (q+1) t (stageDifferential k (A:=A) (B:=shiftOne31 B) q t a)))
    rw [shiftTarget_fixed_d31, map_neg]
  exact LinearMap.congr_fun h x

#print axioms shiftTargetFull_j31
#print axioms shiftTargetFull_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end
