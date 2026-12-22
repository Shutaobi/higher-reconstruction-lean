import HigherReconstruction.DiagonalBRTVNativeBoundedZeroTable31
import HigherReconstruction.DiagonalBRTVBoundedNativeConeSplit31
import HigherReconstruction.DiagonalBRTVMarkedSplitCone31

/-!
The literal bounded complex cone is the strong represented cone in the
actual prequotient. All four entries are the real source/target maps
of the same cone, with products read in the zero-length subtable.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
local notation "T" => nativeBoundedZeroTable31 k K

variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)
local notation "C₀" => NativeCone31.cone f hf
local notation "i₀" => NativeCone31.targetIn f hf
local notation "p₀" => NativeCone31.targetOut f hf
local notation "jₘ" => NativeCone31.sourceIn f hf
local notation "q₁" => NativeCone31.sourceOut f hf

def nativeBoundedZeroConeTest31 : (T).Test A B C₀ where
  f := nativeBoundedZeroCycle31 k K 0 f hf
  i := nativeBoundedZeroCycle31 k K 0 i₀ (NativeCone31.targetIn_closed f hf)
  h := ULift.up jₘ
  dh := by
    change ULift.up (delta (-1) jₘ) =
      nativeZeroMul31 k K (zero_add (0:ℤ)) (ULift.up i₀) (ULift.up f)
    rw [nativeZeroMul_read31,regrade_refl_word,NativeCone31.sourceIn_delta]

def nativeBoundedZeroConeSplit31 : Table.SplitConeMatrix31 (nativeBoundedZeroConeTest31 k K f hf) where
  p := ULift.up p₀
  q := ULift.up q₁
  pi := by
    change nativeZeroMul31 k K (zero_add (0:ℤ)) (ULift.up p₀) (ULift.up i₀) =
      ULift.up (idHom B)
    rw [nativeZeroMul_read31,regrade_refl_word,NativeCone31.targetOut_targetIn]
  pj := by
    change nativeZeroMul31 k K (zero_add (-1:ℤ)) (ULift.up p₀) (ULift.up jₘ) = 0
    rw [nativeZeroMul_read31,regrade_refl_word,NativeCone31.targetOut_sourceIn]
    rfl
  qi := by
    change nativeZeroMul31 k K (add_zero (1:ℤ)) (ULift.up q₁) (ULift.up i₀) = 0
    rw [nativeZeroMul_read31,regrade_refl_word,NativeCone31.sourceOut_targetIn]
    rfl
  qj := by
    change nativeZeroMul31 k K (show (1:ℤ)+(-1)=0 by decide) (ULift.up q₁) (ULift.up jₘ) =
      ULift.up (idHom A)
    rw [nativeZeroMul_read31,regrade_refl_word,NativeCone31.sourceOut_sourceIn]
  split := by
    change nativeZeroMul31 k K (zero_add (0:ℤ)) (ULift.up i₀) (ULift.up p₀) +
      nativeZeroMul31 k K (show (-1:ℤ)+1=0 by decide) (ULift.up jₘ) (ULift.up q₁) =
        ULift.up (idHom C₀)
    rw [nativeZeroMul_read31,nativeZeroMul_read31,regrade_refl_word,regrade_refl_word]
    exact congrArg ULift.up (NativeCone31.targetIn_targetOut_add_sourceIn_sourceOut f hf)

theorem nativeBoundedZeroCones31 : (T).Cones := by
  intro X Y u
  let v : Homogeneous X Y 0 := u.val.down
  have hv : delta 0 v = 0 :=
    congrArg (fun x : (block k K X 0 Y 1 : Type (u+1)) => x.down) u.property
  let c := nativeBoundedZeroConeTest31 k K v hv
  refine ⟨NativeCone31.cone v hv,c,?_,(nativeBoundedZeroConeSplit31 k K v hv).represents⟩
  apply Subtype.ext
  exact ULift.up_down _

#print axioms nativeBoundedZeroConeTest31
#print axioms nativeBoundedZeroConeSplit31
#print axioms nativeBoundedZeroCones31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
