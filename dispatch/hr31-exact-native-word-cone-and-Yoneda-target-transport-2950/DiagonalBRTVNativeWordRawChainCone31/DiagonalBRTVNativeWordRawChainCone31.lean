import HigherReconstruction.DiagonalBRTVNativeBoundedZeroCones31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroIngress31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! Transport the literal split cone of a raw native chain map to the actual
word table by its checked strict length-zero ingress. This concerns every raw
chain map, without claiming that every arbitrary word arrow is native. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
open DiagonalClasses (onCycles)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
local notation "T" => nativeWordTable31 k K
local notation "J" => nativeBoundedZeroIngress31 k K

def nativeWordChainCycle31 (f : A ⟶ B) : (T).ZMap A B 0 :=
  let v := ofChain (A:=A) (B:=B) f
  onCycles ((J).map A B) 0 (nativeBoundedZeroCycle31 k K 0 v.val v.property)

theorem nativeWordChainCycle_val31 (f : A ⟶ B) :
    (nativeWordChainCycle31 k K f).val = zeroWord k K (ofChain (A:=A) (B:=B) f).val := rfl

def nativeWordRawChainConeTest31 (f : A ⟶ B) : (T).Test A B (chainCone31 f) :=
  let v := ofChain (A:=A) (B:=B) f
  (J).pushTest (nativeBoundedZeroConeTest31 k K v.val v.property)

theorem nativeWordRawChainConeTest_represents31 (f : A ⟶ B) :
    (nativeWordRawChainConeTest31 k K f).represents :=
  let v := ofChain (A:=A) (B:=B) f
  ((J).pushSplit (nativeBoundedZeroConeSplit31 k K v.val v.property)).represents

theorem nativeWordRawChainConeTest_f31 (f : A ⟶ B) :
    (nativeWordRawChainConeTest31 k K f).f = nativeWordChainCycle31 k K f := rfl

theorem nativeWordRawChainConeTest_i31 (f : A ⟶ B) :
    (nativeWordRawChainConeTest31 k K f).i =
      nativeWordChainCycle31 k K
        (show B ⟶ chainCone31 f from
          let v := ofChain (A:=A) (B:=B) f
          chainFromCycle (NativeCone31.targetIn v.val v.property)
            (NativeCone31.targetIn_closed v.val v.property)) := rfl

#print axioms nativeWordChainCycle_val31
#print axioms nativeWordRawChainConeTest31
#print axioms nativeWordRawChainConeTest_represents31
#print axioms nativeWordRawChainConeTest_f31
#print axioms nativeWordRawChainConeTest_i31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
