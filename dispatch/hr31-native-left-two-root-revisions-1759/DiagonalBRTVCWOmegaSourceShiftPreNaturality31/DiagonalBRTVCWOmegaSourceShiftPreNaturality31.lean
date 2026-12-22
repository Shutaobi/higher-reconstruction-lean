import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftInverseFull31

/-! The actual source shift on Ω carriers and colimit respects ordinary
precomposition in the same model. The inverse therefore removes the
common literal [1] from the shifted defect of the cone inclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31 shiftOneMap31)
open BoundedSingularStage (Carrier)
open BoundedSingularInternal (preCast)
open BoundedSingularHom (Limit j)
open BoundedSingularPreStage (pre)
open BoundedSingularPre (preLimit pre_j)
open GenericRaw (eps)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem shiftSource_pre_stage31 (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ)
    (a : Carrier k B C t q) :
    shiftSourceLinear31 k A C q t (pre k (A:=A) (B:=B) (C:=C) f q t a) =
      pre k (A:=shiftOne31 A) (B:=shiftOne31 B) (C:=C) (shiftOneMap31 f) (q+1) t
        (shiftSourceLinear31 k B C q t a) := by
  funext p i
  let m := atStage k (M:=A.term (i+1)) (N:=B.term (i+1)) p (f.app (i+1))
  change eps k p • (preCast k C q p t i).comp ((a p (i+1)).comp m) =
    (eps k p • (preCast k C q p t i).comp (a p (i+1))).comp m
  simp only [LinearMap.smul_comp,LinearMap.comp_assoc]

theorem shiftSource_pre_limit31 (f : Chain A.cochain B.cochain) (q : ℤ) (x : Limit k B C q) :
    shiftSourceFull31 k A C q (preLimit k (A:=A) (B:=B) (C:=C) f q x) =
      preLimit k (A:=shiftOne31 A) (B:=shiftOne31 B) (C:=C) (shiftOneMap31 f) (q+1)
        (shiftSourceFull31 k B C q x) := by
  have he : (shiftSourceFull31 k A C q).comp (preLimit k (A:=A) (B:=B) (C:=C) f q) =
      (preLimit k (A:=shiftOne31 A) (B:=shiftOne31 B) (C:=C) (shiftOneMap31 f) (q+1)).comp
        (shiftSourceFull31 k B C q) := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change shiftSourceFull31 k A C q (preLimit k (A:=A) (B:=B) (C:=C) f q (j k B C q t a)) =
      preLimit k (A:=shiftOne31 A) (B:=shiftOne31 B) (C:=C) (shiftOneMap31 f) (q+1)
        (shiftSourceFull31 k B C q (j k B C q t a))
    rw [pre_j, shiftSourceFull_j31, shiftSourceFull_j31, pre_j]
    exact congrArg (j k (shiftOne31 A) C (q+1) t) (shiftSource_pre_stage31 k f q t a)
  exact LinearMap.congr_fun he x

theorem prePlus_shifted_back31 (f : Chain A.cochain B.cochain) (q : ℤ) (x : Limit k B C q) :
    shiftSourceBackFull31 k A C q
        (preOrdinaryPlusOne31 k (A:=shiftOne31 A) (B:=B) (C:=C) (shiftOneMap31 f) q x) =
      preLimit k (A:=A) (B:=B) (C:=C) f q x := by
  change shiftSourceBackFull31 k A C q
    (preLimit k (A:=shiftOne31 A) (B:=shiftOne31 B) (C:=C) (shiftOneMap31 f) (q+1)
      (shiftSourceFull31 k B C q x)) = _
  rw [← shiftSource_pre_limit31,shiftSourceBackFull_left31]

#print axioms shiftSource_pre_stage31
#print axioms shiftSource_pre_limit31
#print axioms prePlus_shifted_back31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end
