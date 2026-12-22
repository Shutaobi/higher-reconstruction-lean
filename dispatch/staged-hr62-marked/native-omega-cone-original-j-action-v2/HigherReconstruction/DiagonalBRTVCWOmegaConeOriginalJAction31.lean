import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeSourceJ31
import HigherReconstruction.DiagonalBRTVCWOmegaRawPreDefectFull31
import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftPreNaturality31

/-! The original degree−1 cone inclusion J acts on the right of the
actual full SY Hom by the inverse source shift of its literal raw
degree-zero action. Its exact defect is the ordinary precomposition
by i f, and it is right-inverse to odd precomposition by p. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta shiftOne31 shiftOneMap31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularStage (Carrier)
open BoundedSingularHom (Limit j differential)
open BoundedSingularPre (preLimit pre_j)
open BoundedSingularPreStage (pre)
open BoundedExterior (exteriorSign)
open OmegaRawPreFamily31 (rawPreStage31 rawPreLinear31 rawPreFull31 rawPreFull_j31 rawPreFull_defect31)
open OmegaSourceShift31 (shiftSourceFull31 shiftSourceBackFull31 shiftSourceBackFull_left31 shiftSourceBackFull_d31
  preOrdinaryPlusOne31 prePlus_shifted_back31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)
local notation "K" => cone f hf
local notation "J" => coneSourceInShifted31 f hf
local notation "p" => coneSourceOutChain31 f hf
local notation "i" => coneTargetInChain31 f hf
local notation "I" => Chain.comp (coneTargetInChain31 f hf) (coneMarkedArrowChain31 f hf)

def rawPreOriginalConeJ31 (q : ℤ) : Limit k K C (q+1) →ₗ[k] Limit k A C q :=
  (shiftSourceBackFull31 k A C q).comp (rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J (q+1))

private theorem cone_pre_p_then_J_stage31 (q : ℤ) (t : ℕ) (a : Carrier k (shiftOne31 A) C t q) :
    rawPreLinear31 k (A:=shiftOne31 A) (B:=K) (C:=C) J q t
      (pre k (A:=K) (B:=shiftOne31 A) (C:=C) p q t a) = a := by
  funext r j0
  have hPJ : ((p).app j0).comp (J j0) = (LinearMap.id : A.cochain.X (j0+1) →ₗ[R] A.cochain.X (j0+1)) := by
    apply LinearMap.ext
    intro x
    rfl
  change ((a r j0).comp
      (atStage k (M:=(K).term j0) (N:=(shiftOne31 A).term j0) r ((p).app j0))).comp
    (atStage k (M:=(shiftOne31 A).term j0) (N:=(K).term j0) r (J j0)) = a r j0
  rw [LinearMap.comp_assoc,
    ← atStage_comp k (M:=(shiftOne31 A).term j0) (N:=(K).term j0) (T:=(shiftOne31 A).term j0) r (J j0) ((p).app j0),
    hPJ, atStage_id, LinearMap.comp_id]

private theorem cone_pre_p_then_J_full31 (q : ℤ) (x : Limit k (shiftOne31 A) C q) :
    rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J q
      (preLimit k (A:=K) (B:=shiftOne31 A) (C:=C) p q x) = x := by
  have h : (rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J q).comp
      (preLimit k (A:=K) (B:=shiftOne31 A) (C:=C) p q) = LinearMap.id := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J q
        (preLimit k (A:=K) (B:=shiftOne31 A) (C:=C) p q (j k (shiftOne31 A) C q t a)) =
      j k (shiftOne31 A) C q t a
    rw [pre_j,rawPreFull_j31,cone_pre_p_then_J_stage31]
  exact LinearMap.congr_fun h x

theorem cone_pre_p_then_original_J31 (q : ℤ) (x : Limit k A C q) :
    rawPreOriginalConeJ31 k (C:=C) f hf q (preOrdinaryPlusOne31 k (A:=K) (B:=A) (C:=C) p q x) = x := by
  change shiftSourceBackFull31 k A C q
    (rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J (q+1)
      (preLimit k (A:=K) (B:=shiftOne31 A) (C:=C) p (q+1) (shiftSourceFull31 k A C q x))) = x
  rw [cone_pre_p_then_J_full31,shiftSourceBackFull_left31]

theorem rawPreOriginalConeJ_defect31 (q : ℤ) (x : Limit k K C (q+1)) :
    differential k A C q (rawPreOriginalConeJ31 k (C:=C) f hf q x) -
        rawPreOriginalConeJ31 k (C:=C) f hf (q+1) (differential k K C (q+1) x) =
      exteriorSign k (q+1) • preLimit k (A:=A) (B:=K) (C:=C) I (q+1) x := by
  change differential k A C q
      (shiftSourceBackFull31 k A C q (rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J (q+1) x)) -
    shiftSourceBackFull31 k A C (q+1) (rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=C) J ((q+1)+1)
      (differential k K C (q+1) x)) = _
  rw [shiftSourceBackFull_d31,← map_sub]
  rw [rawPreFull_defect31 k (C:=C) J (shiftOneMap31 I) (coneSourceInShifted_defect31 f hf),map_smul,
    prePlus_shifted_back31]

#print axioms cone_pre_p_then_original_J31
#print axioms rawPreOriginalConeJ_defect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
