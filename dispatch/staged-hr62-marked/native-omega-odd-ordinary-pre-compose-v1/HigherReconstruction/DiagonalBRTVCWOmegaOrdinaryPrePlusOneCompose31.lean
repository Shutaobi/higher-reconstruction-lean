import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryInterchange31
import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftPreNaturality31

/-! Right composition of the odd ordinary maps used by the actual cone
sequence, on the original full SY colimit. No arbitrary cup of two
positive-arity cochains is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31 shiftOneMap31)
open BoundedSingularHom (Limit j)
open BoundedSingularStage (Carrier)
open BoundedSingularPre (preLimit pre_j)
open BoundedSingularPreStage (pre)
open OmegaTargetShift31 (ordinaryPre_comp31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem ordinaryPre_afterPlusOne31 (f : Chain A.cochain B.cochain)
    (g : Chain B.cochain (shiftOne31 C).cochain) (q : ℤ) (x : Limit k C D q) :
    preLimit k (A:=A) (B:=B) (C:=D) f (q+1)
        (preOrdinaryPlusOne31 k (A:=B) (B:=C) (C:=D) g q x) =
      preOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) (Chain.comp g f) q x := by
  change preLimit k (A:=A) (B:=B) (C:=D) f (q+1)
      (preLimit k (A:=B) (B:=shiftOne31 C) (C:=D) g (q+1) (shiftSourceFull31 k C D q x)) =
    preLimit k (A:=A) (B:=shiftOne31 C) (C:=D) (Chain.comp g f) (q+1) (shiftSourceFull31 k C D q x)
  exact ordinaryPre_comp31 k f g (q+1) (shiftSourceFull31 k C D q x)

theorem prePlusOne_afterOrdinary31 (f : Chain B.cochain C.cochain)
    (g : Chain A.cochain (shiftOne31 B).cochain) (q : ℤ) (x : Limit k C D q) :
    preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) g q
        (preLimit k (A:=B) (B:=C) (C:=D) f q x) =
      preOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) (Chain.comp (shiftOneMap31 f) g) q x := by
  change preLimit k (A:=A) (B:=shiftOne31 B) (C:=D) g (q+1)
      (shiftSourceFull31 k B D q (preLimit k (A:=B) (B:=C) (C:=D) f q x)) =
    preLimit k (A:=A) (B:=shiftOne31 C) (C:=D) (Chain.comp (shiftOneMap31 f) g) (q+1)
      (shiftSourceFull31 k C D q x)
  rw [shiftSource_pre_limit31]
  exact ordinaryPre_comp31 k g (shiftOneMap31 f) (q+1) (shiftSourceFull31 k C D q x)

theorem ordinaryPre_vanishes31 (f : Chain A.cochain B.cochain)
    (h : ∀ i, f.app i = 0) (q : ℤ) (x : Limit k B C q) :
    preLimit k (A:=A) (B:=B) (C:=C) f q x = 0 := by
  have he : preLimit k (A:=A) (B:=B) (C:=C) f q = 0 := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change preLimit k (A:=A) (B:=B) (C:=C) f q (j k B C q t a) = 0
    rw [pre_j]
    have hz : pre k (A:=A) (B:=B) (C:=C) f q t a = 0 := by
      funext p i
      simp only [pre,h,map_zero,LinearMap.comp_zero,Pi.zero_apply]
    rw [hz,map_zero]
  exact LinearMap.congr_fun he x

theorem prePlusOne_vanishes31 (f : Chain A.cochain (shiftOne31 B).cochain)
    (h : ∀ i, f.app i = 0) (q : ℤ) (x : Limit k B C q) :
    preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q x = 0 := by
  change preLimit k (A:=A) (B:=shiftOne31 B) (C:=C) f (q+1) (shiftSourceFull31 k B C q x) = 0
  exact ordinaryPre_vanishes31 k f h (q+1) (shiftSourceFull31 k B C q x)

#print axioms ordinaryPre_afterPlusOne31
#print axioms prePlusOne_afterOrdinary31
#print axioms prePlusOne_vanishes31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end
