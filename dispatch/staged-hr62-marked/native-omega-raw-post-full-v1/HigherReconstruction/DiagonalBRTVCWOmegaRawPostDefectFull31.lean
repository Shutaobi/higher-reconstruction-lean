import HigherReconstruction.DiagonalBRTVCWOmegaRawPostDefectStage31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePost31

/-! The actual cofinal Ω colimit of the raw degree-zero ordinary
postcomposition, together with its precise differential defect. The
family need not be closed; one must keep its genuine δ, not add a
new chain-map axiom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPostFamily31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularHom (Limit j rise differential differential_j thetaCycle)
open OmegaTargetShift31 (shiftTargetLinear31 postOrdinaryPlusOne31 postOrdinaryPlusOne_j31)
open BoundedSingularPostStage (postStageLinear31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem rawPost_natural31 (g : Family0 B C) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q t).comp (rise k A B q s t h) =
      (rise k A C q s t h).comp (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=A) (B:=B) q n)
    (fun n => transitionLinear k (A:=A) (B:=C) q n)
    (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q)
    (fun n => LinearMap.ext fun a => (rawPost_transition31 k (A:=A) g q n a).symm)
    s t h

def rawPostFull31 (g : Family0 B C) (q : ℤ) : Limit k A B q →ₗ[k] Limit k A C q :=
  Module.DirectLimit.map (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q)
    (rawPost_natural31 k (A:=A) (B:=B) (C:=C) g q)

theorem rawPostFull_j31 (g : Family0 B C) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    rawPostFull31 k (A:=A) (B:=B) (C:=C) g q (j k A B q t a) =
      j k A C q t (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q t a) :=
  Module.DirectLimit.map_apply_of (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q)
    (rawPost_natural31 k (A:=A) (B:=B) (C:=C) g q) a

theorem rawPostFull_defect31 (g : Family0 B C) (h : Chain B.cochain (shiftOne31 C).cochain)
    (hh : DefectEq31 g h) (q : ℤ) (x : Limit k A B q) :
    differential k A C q (rawPostFull31 k (A:=A) (B:=B) (C:=C) g q x) -
        rawPostFull31 k (A:=A) (B:=B) (C:=C) g (q+1) (differential k A B q x) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) h q x := by
  have he : (differential k A C q).comp (rawPostFull31 k (A:=A) (B:=B) (C:=C) g q) -
      (rawPostFull31 k (A:=A) (B:=B) (C:=C) g (q+1)).comp (differential k A B q) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) h q := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change differential k A C q
        (rawPostFull31 k (A:=A) (B:=B) (C:=C) g q (j k A B q t a)) -
      rawPostFull31 k (A:=A) (B:=B) (C:=C) g (q+1)
        (differential k A B q (j k A B q t a)) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) h q (j k A B q t a)
    rw [rawPostFull_j31, differential_j, differential_j, rawPostFull_j31, postOrdinaryPlusOne_j31]
    change j k A C (q+1) t
        (stageDifferential k (A:=A) (B:=C) q t (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q t a)) -
      j k A C (q+1) t (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g (q+1) t
        (stageDifferential k (A:=A) (B:=B) q t a)) = _
    rw [← map_sub]
    exact congrArg (j k A C (q+1) t) (rawPost_total_defect31 k (A:=A) g h hh q t a)
  exact LinearMap.congr_fun he x

#print axioms rawPostFull_j31
#print axioms rawPostFull_defect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPostFamily31
end
