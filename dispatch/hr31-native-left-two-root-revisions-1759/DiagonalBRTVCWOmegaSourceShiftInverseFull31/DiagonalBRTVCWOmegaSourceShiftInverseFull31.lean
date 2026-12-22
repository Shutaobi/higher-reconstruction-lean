import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftInverseStage31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePre31

/-! The inverse of the real source shift on the full Ω colimit, proved
from the verified signs and the explicit stagewise two-sided inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularHom (Limit rise j differential)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (B C : BoundedCoh R)

private theorem shiftSourceBack_next31 (q : ℤ) (t : ℕ) (x : Carrier k (shiftOne31 B) C t (q+1)) :
    shiftSourceBackLinear31 k B C q (t+1)
        (transitionLinear k (A:=shiftOne31 B) (B:=C) (q+1) t x) =
      transitionLinear k (A:=B) (B:=C) q t (shiftSourceBackLinear31 k B C q t x) := by
  apply (Function.LeftInverse.injective (shiftSourceBack_left31 k B C q (t+1)))
  rw [shiftSourceBack_right31, ← shiftSource_transition31, shiftSourceBack_right31]

theorem shiftSourceBack_natural31 (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (shiftSourceBackLinear31 k B C q t).comp (rise k (shiftOne31 B) C (q+1) s t h) =
      (rise k B C q s t h).comp (shiftSourceBackLinear31 k B C q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=shiftOne31 B) (B:=C) (q+1) n)
    (fun n => transitionLinear k (A:=B) (B:=C) q n)
    (shiftSourceBackLinear31 k B C q)
    (fun n => LinearMap.ext fun a => shiftSourceBack_next31 k B C q n a) s t h

def shiftSourceBackFull31 (q : ℤ) : Limit k (shiftOne31 B) C (q+1) →ₗ[k] Limit k B C q :=
  Module.DirectLimit.map (shiftSourceBackLinear31 k B C q) (shiftSourceBack_natural31 k B C q)

theorem shiftSourceBackFull_j31 (q : ℤ) (t : ℕ) (a : Carrier k (shiftOne31 B) C t (q+1)) :
    shiftSourceBackFull31 k B C q (j k (shiftOne31 B) C (q+1) t a) =
      j k B C q t (shiftSourceBackLinear31 k B C q t a) :=
  Module.DirectLimit.map_apply_of (shiftSourceBackLinear31 k B C q) (shiftSourceBack_natural31 k B C q) a

theorem shiftSourceBackFull_left31 (q : ℤ) (x : Limit k B C q) :
    shiftSourceBackFull31 k B C q (shiftSourceFull31 k B C q x) = x := by
  have h : (shiftSourceBackFull31 k B C q).comp (shiftSourceFull31 k B C q) = LinearMap.id := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change shiftSourceBackFull31 k B C q (shiftSourceFull31 k B C q (j k B C q t a)) = j k B C q t a
    rw [shiftSourceFull_j31, shiftSourceBackFull_j31, shiftSourceBack_left31]
  exact LinearMap.congr_fun h x

theorem shiftSourceBackFull_right31 (q : ℤ) (x : Limit k (shiftOne31 B) C (q+1)) :
    shiftSourceFull31 k B C q (shiftSourceBackFull31 k B C q x) = x := by
  have h : (shiftSourceFull31 k B C q).comp (shiftSourceBackFull31 k B C q) = LinearMap.id := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change shiftSourceFull31 k B C q
        (shiftSourceBackFull31 k B C q (j k (shiftOne31 B) C (q+1) t a)) =
      j k (shiftOne31 B) C (q+1) t a
    rw [shiftSourceBackFull_j31, shiftSourceFull_j31, shiftSourceBack_right31]
  exact LinearMap.congr_fun h x

theorem shiftSourceBackFull_d31 (q : ℤ) (x : Limit k (shiftOne31 B) C (q+1)) :
    differential k B C q (shiftSourceBackFull31 k B C q x) =
      shiftSourceBackFull31 k B C (q+1) (differential k (shiftOne31 B) C (q+1) x) := by
  apply (Function.LeftInverse.injective (shiftSourceBackFull_left31 k B C (q+1)))
  rw [← shiftSourceFull_d31, shiftSourceBackFull_right31, shiftSourceBackFull_right31]

#print axioms shiftSourceBackFull_j31
#print axioms shiftSourceBackFull_left31
#print axioms shiftSourceBackFull_right31
#print axioms shiftSourceBackFull_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end
