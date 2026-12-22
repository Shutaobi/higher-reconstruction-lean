import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightInputs31
import HigherReconstruction.DiagonalBRTVCWOmegaRawPreDefectFull31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPrePlusOneCompose31

/-! On the same full SY, pulling a raw action of the negative original
cone projection back along the original inclusion gives minus the
identity. Pulling the odd p action back along i gives zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta shiftOne31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularStage (Carrier)
open BoundedSingularHom (Limit j)
open BoundedSingularPreStage (pre)
open BoundedSingularPre (preLimit pre_j)
open OmegaRawPreFamily31 (rawPreLinear31 rawPreStage31 rawPreFull31 rawPreFull_j31)
open OmegaSourceShift31 (preOrdinaryPlusOne31 ordinaryPre_afterPlusOne31 prePlusOne_vanishes31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private theorem cone_i_negQ_stage31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    pre k (A:=B) (B:=cone f hf) (C:=C) (coneTargetInChain31 f hf) q t
        (rawPreLinear31 k (A:=cone f hf) (B:=B) (C:=C) (negativeConeTargetOut31 f hf) q t a) = -a := by
  funext p i
  let K := cone f hf
  let Q := negativeConeTargetOut31 f hf
  let ι := coneTargetInChain31 f hf
  have hQ : (Q i).comp (ι.app i) = -(LinearMap.id : B.cochain.X i →ₗ[R] B.cochain.X i) := by
    apply LinearMap.ext
    intro x
    rfl
  change ((a p i).comp (atStage k (M:=K.term i) (N:=B.term i) p (Q i))).comp
      (atStage k (M:=B.term i) (N:=K.term i) p (ι.app i)) = -(a p i)
  rw [LinearMap.comp_assoc, ← atStage_comp k (M:=B.term i) (N:=K.term i) (T:=B.term i) p (ι.app i) (Q i),
    hQ,map_neg,atStage_id,LinearMap.comp_neg,LinearMap.comp_id]

theorem cone_i_negQ31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) (q : ℤ) (x : Limit k B C q) :
    preLimit k (A:=B) (B:=cone f hf) (C:=C) (coneTargetInChain31 f hf) q
        (rawPreFull31 k (A:=cone f hf) (B:=B) (C:=C) (negativeConeTargetOut31 f hf) q x) = -x := by
  let K := cone f hf
  let Q := negativeConeTargetOut31 f hf
  let ι := coneTargetInChain31 f hf
  have h : (preLimit k (A:=B) (B:=K) (C:=C) ι q).comp (rawPreFull31 k (A:=K) (B:=B) (C:=C) Q q) =
      -(LinearMap.id : Limit k B C q →ₗ[k] Limit k B C q) := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change preLimit k (A:=B) (B:=K) (C:=C) ι q
        (rawPreFull31 k (A:=K) (B:=B) (C:=C) Q q (j k B C q t a)) = -(j k B C q t a)
    rw [rawPreFull_j31,pre_j,← map_neg]
    exact congrArg (j k B C q t) (cone_i_negQ_stage31 k f hf q t a)
  exact LinearMap.congr_fun h x

theorem cone_i_prePlus_p_zero31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) (q : ℤ) (x : Limit k A C q) :
    preLimit k (A:=B) (B:=cone f hf) (C:=C) (coneTargetInChain31 f hf) (q+1)
        (preOrdinaryPlusOne31 k (A:=cone f hf) (B:=A) (C:=C) (coneSourceOutChain31 f hf) q x) = 0 := by
  rw [ordinaryPre_afterPlusOne31]
  apply prePlusOne_vanishes31
  intro i
  apply LinearMap.ext
  intro x
  rfl

#print axioms cone_i_negQ31
#print axioms cone_i_prePlus_p_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
