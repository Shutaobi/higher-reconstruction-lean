import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftFixed31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPre

/-! Actual degree +1 ordinary precomposition on the singular colimit,
induced by a literal native map to B[1]. The Koszul sign is (-1)^p at
source arity p. Unlike the left post action, the right action commutes
with the differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier idx transitionLinear)
open BoundedSingularInternal (preCast)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularHom (Limit rise j differential differential_j)
open BoundedSingularPre (preFullChain preLimit pre_j)
open BoundedSingularPreStage (pre)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem shiftSource_natural31 (B C : BoundedCoh R) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (shiftSourceLinear31 k B C q t).comp (rise k B C q s t h) =
      (rise k (shiftOne31 B) C (q+1) s t h).comp (shiftSourceLinear31 k B C q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=B) (B:=C) q n)
    (fun n => transitionLinear k (A:=shiftOne31 B) (B:=C) (q+1) n)
    (shiftSourceLinear31 k B C q)
    (fun n => LinearMap.ext fun a => (shiftSource_transition31 k q n a).symm)
    s t h

def shiftSourceFull31 (B C : BoundedCoh R) (q : ℤ) :
    Limit k B C q →ₗ[k] Limit k (shiftOne31 B) C (q+1) :=
  Module.DirectLimit.map (shiftSourceLinear31 k B C q) (shiftSource_natural31 k B C q)

theorem shiftSourceFull_j31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    shiftSourceFull31 k B C q (j k B C q t a) =
      j k (shiftOne31 B) C (q+1) t (shiftSourceLinear31 k B C q t a) :=
  Module.DirectLimit.map_apply_of (shiftSourceLinear31 k B C q) (shiftSource_natural31 k B C q) a

theorem shiftSourceFull_d31 (B C : BoundedCoh R) (q : ℤ) (x : Limit k B C q) :
    differential k (shiftOne31 B) C (q+1) (shiftSourceFull31 k B C q x) =
      shiftSourceFull31 k B C (q+1) (differential k B C q x) := by
  have h :
      (differential k (shiftOne31 B) C (q+1)).comp (shiftSourceFull31 k B C q) =
        (shiftSourceFull31 k B C (q+1)).comp (differential k B C q) := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change differential k (shiftOne31 B) C (q+1) (shiftSourceFull31 k B C q (j k B C q t a)) =
      shiftSourceFull31 k B C (q+1) (differential k B C q (j k B C q t a))
    rw [shiftSourceFull_j31, differential_j, differential_j, shiftSourceFull_j31]
    exact congrArg (j k (shiftOne31 B) C ((q+1)+1) t) (shiftSource_fixed_d31 k q t a)
  exact LinearMap.congr_fun h x

variable {A B C : BoundedCoh R}

def preOrdinaryPlusOne31 (f : Chain A.cochain (shiftOne31 B).cochain) (q : ℤ) :
    Limit k B C q →ₗ[k] Limit k A C (q+1) :=
  ((preFullChain k (A:=A) (B:=shiftOne31 B) (C:=C) f).app (q+1)).comp (shiftSourceFull31 k B C q)

theorem preOrdinaryPlusOne_j31 (f : Chain A.cochain (shiftOne31 B).cochain)
    (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q (j k B C q t a) =
      j k A C (q+1) t (pre k (A:=A) (B:=shiftOne31 B) (C:=C) f (q+1) t
        (shiftSourceLinear31 k B C q t a)) := by
  change preLimit k (A:=A) (B:=shiftOne31 B) (C:=C) f (q+1)
      (shiftSourceFull31 k B C q (j k B C q t a)) = _
  rw [shiftSourceFull_j31, pre_j]

theorem preOrdinaryPlusOne_row31 (f : Chain A.cochain (shiftOne31 B).cochain)
    (q : ℤ) (p t : ℕ) (i : ℤ) (a : Carrier k B C t q) :
    pre k (A:=A) (B:=shiftOne31 B) (C:=C) f (q+1) t (shiftSourceLinear31 k B C q t a) p i =
      GenericRaw.eps k p • ((preCast k C q p t i).comp (a p (i+1))).comp
        (atStage k (M:=A.term i) (N:=(shiftOne31 B).term i) p (f.app i)) := by
  change (GenericRaw.eps k p • (preCast k C q p t i).comp (a p (i+1))).comp
      (atStage k (M:=A.term i) (N:=(shiftOne31 B).term i) p (f.app i)) = _
  rw [LinearMap.smul_comp]

theorem preOrdinaryPlusOne_d31 (f : Chain A.cochain (shiftOne31 B).cochain)
    (q : ℤ) (x : Limit k B C q) :
    differential k A C (q+1) (preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q x) =
      preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f (q+1) (differential k B C q x) := by
  change differential k A C (q+1) (preLimit k (A:=A) (B:=shiftOne31 B) (C:=C) f (q+1)
      (shiftSourceFull31 k B C q x)) =
    preLimit k (A:=A) (B:=shiftOne31 B) (C:=C) f ((q+1)+1)
      (shiftSourceFull31 k B C (q+1) (differential k B C q x))
  have h := (preFullChain k (A:=A) (B:=shiftOne31 B) (C:=C) f).comm (q+1) (shiftSourceFull31 k B C q x)
  change differential k A C (q+1) (preLimit k (A:=A) (B:=shiftOne31 B) (C:=C) f (q+1)
      (shiftSourceFull31 k B C q x)) =
    preLimit k (A:=A) (B:=shiftOne31 B) (C:=C) f ((q+1)+1)
      (differential k (shiftOne31 B) C (q+1) (shiftSourceFull31 k B C q x)) at h
  rw [h,shiftSourceFull_d31]

#print axioms shiftSourceFull_j31
#print axioms shiftSourceFull_d31
#print axioms preOrdinaryPlusOne_j31
#print axioms preOrdinaryPlusOne_row31
#print axioms preOrdinaryPlusOne_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end
