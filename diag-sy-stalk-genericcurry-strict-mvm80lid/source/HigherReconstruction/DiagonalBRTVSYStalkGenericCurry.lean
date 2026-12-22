import HigherReconstruction.DiagonalBRTVSYStalkGenericMultilinear
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# The literal scalar-unit quotient in the first multilinear slot

The actual raw coface enters the submodule of maps killing every
scalar slot. Left currying preserves that submodule in the remaining
slots and kills the scalar-unit image in the first slot. The literal
head letter quotient and its pure evaluation are constructed here.
Iteration through the normalized tensor tower is separate.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericCurry

universe u v
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (X : Type v) [AddCommGroup X] [Module k X]

abbrev RawMap (m : ℕ) := MultilinearMap k (fun _ : Fin m => R) X

/-- All scalar-slot vanishing conditions, in the original raw coordinates. -/
def good (m : ℕ) : Submodule k (RawMap k R X m) where
  carrier := {f | ∀ (w : Fin m → R) (i : Fin m) (c : k),
    f (Function.update w i (algebraMap k R c)) = 0}
  zero_mem' := by
    intro w i c
    exact MultilinearMap.zero_apply _
  add_mem' := by
    intro F G hF hG w i c
    change (F + G) (Function.update w i (algebraMap k R c)) = 0
    rw [MultilinearMap.add_apply, hF w i c, hG w i c, add_zero]
  smul_mem' := by
    intro c F hF w i a
    change (c • F) (Function.update w i (algebraMap k R a)) = 0
    rw [MultilinearMap.smul_apply, hF w i a, smul_zero]

theorem good_kills (m : ℕ) (F : good k R X m) (w : Fin m → R) (i : Fin m) (c : k) :
    F.val (Function.update w i (algebraMap k R c)) = 0 :=
  F.property w i c

/-- Currying the first raw letter preserves vanishing in all tail slots. -/
def curry (m : ℕ) (F : good k R X (m + 1)) : R →ₗ[k] good k R X m :=
  F.val.curryLeft.codRestrict (good k R X m) (by
    intro r w i c
    change F.val.curryLeft r (Function.update w i (algebraMap k R c)) = 0
    rw [MultilinearMap.curryLeft_apply, Fin.cons_update]
    exact good_kills k R X (m + 1) F (Fin.cons r w) i.succ c)

theorem curry_apply (m : ℕ) (F : good k R X (m + 1)) (r : R) (w : Fin m → R) :
    (curry k R X m F r).val w = F.val (Fin.cons r w) := rfl

theorem curry_scalar (m : ℕ) (F : good k R X (m + 1)) (c : k) :
    curry k R X m F (algebraMap k R c) = 0 := by
  apply Subtype.ext
  apply MultilinearMap.ext
  intro w
  change (curry k R X m F (algebraMap k R c)).val w = 0
  have hw : Function.update (Fin.cons (α := fun _ : Fin (m + 1) => R) 0 w)
      (0 : Fin (m + 1)) (algebraMap k R c) = Fin.cons (algebraMap k R c) w := by
    rw [Fin.update_cons_zero]
  rw [curry_apply, ← hw]
  exact good_kills k R X (m + 1) F (Fin.cons 0 w) 0 c

theorem head_kernel (m : ℕ) (F : good k R X (m + 1)) :
    LinearMap.range (Algebra.linearMap k R) ≤ LinearMap.ker (curry k R X m F) := by
  intro r hr
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hr
  rw [← hc]
  exact LinearMap.mem_ker.mpr (curry_scalar k R X m F c)

/-- Exact normalized head slot, with the remaining slots still raw and good. -/
def quotientHead (m : ℕ) (F : good k R X (m + 1)) : Reduced k R →ₗ[k] good k R X m :=
  (LinearMap.range (Algebra.linearMap k R)).liftQ (curry k R X m F) (head_kernel k R X m F)

theorem quotientHead_letter (m : ℕ) (F : good k R X (m + 1)) (r : R) :
    quotientHead k R X m F (letter k r) = curry k R X m F r := rfl

section Actual
variable {M N : Coh R}

/-- The genuine raw coface as a linear family of good multilinear maps.
Normalization is the accepted all-slot proof, not a new premise. -/
def actual (n t : ℕ) : GenericRaw.RowAt k M N n t →ₗ[k]
    good k R (stage k M 0 →ₗ[k] stage k N t) (n + 1) where
  toFun g := ⟨GenericMultilinear.rawMulti k n t g, GenericMultilinear.rawMulti_kills k n t g⟩
  map_add' g h := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro w
    apply LinearMap.ext
    intro x
    change GenericMultilinear.rawMulti k n t (g + h) w x =
      GenericMultilinear.rawMulti k n t g w x + GenericMultilinear.rawMulti k n t h w x
    simpa only [GenericMultilinear.rawMulti_pure] using GenericLinear.cochainAt_add k n t g h w x
  map_smul' c g := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro w
    apply LinearMap.ext
    intro x
    change GenericMultilinear.rawMulti k n t (c • g) w x =
      c • GenericMultilinear.rawMulti k n t g w x
    simpa only [GenericMultilinear.rawMulti_pure] using GenericLinear.cochainAt_smul k n t c g w x

theorem actual_apply (n t : ℕ) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    (actual k R n t g).val w x = GenericRaw.raw k n t g w x :=
  GenericMultilinear.rawMulti_pure k n t g w x

end Actual

#print axioms curry_apply
#print axioms curry_scalar
#print axioms head_kernel
#print axioms quotientHead_letter
#print axioms actual_apply

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericCurry
end
