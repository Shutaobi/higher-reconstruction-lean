import HigherReconstruction.DiagonalBRTVCoherentInverseData31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeInverse31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31

/-!
The actual native zero word and its actual inverse word p epsilon i
are the fixed degree-zero arrows of the coherent inverse certificate.
Both signed degree -1 primitives come from the same literal cone.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)
variable (hC : K (NativeCone31.cone f hf))
local notation "T" => nativeWordTable31 k K

def nativeConeInverseCycle31 : (T).ZMap B A 0 :=
  ⟨nativeConeInverseWord31 k K f hf hC,nativeConeInverseWord31_closed k K f hf hC⟩

private theorem nativeConeCoherent_dA31 :
    ((T).hom A A).d (-1) (nativeConePrimitiveA31 k K f hf hC) =
      (T).m (zero_add (0:ℤ)) (nativeConeInverseCycle31 k K f hf hC).val
        (wordZeroCycle31 k K f hf).val - (T).id A := by
  let x : (T).ZMap A B 0 := wordZeroCycle31 k K f hf
  let y := nativeConeInverseCycle31 k K f hf hC
  have hm : (T).m (zero_add (0:ℤ)) y.val x.val = wordComp0_31 k K A B A y.val x.val :=
    congrArg Subtype.val (nativeWordTable31_zcomp0 k K y x)
  change ((T).hom A A).d (-1) (nativeConePrimitiveA31 k K f hf hC) =
    (T).m (zero_add (0:ℤ)) y.val x.val - (T).id A
  rw [hm]
  exact nativeConePrimitiveA31_d k K f hf hC

private theorem nativeConeCoherent_dB31 :
    ((T).hom B B).d (-1) (-nativeConePrimitiveB31 k K f hf hC) =
      (T).m (zero_add (0:ℤ)) (wordZeroCycle31 k K f hf).val
        (nativeConeInverseCycle31 k K f hf hC).val - (T).id B := by
  let x : (T).ZMap A B 0 := wordZeroCycle31 k K f hf
  let y := nativeConeInverseCycle31 k K f hf hC
  have hm : (T).m (zero_add (0:ℤ)) x.val y.val = wordComp0_31 k K B A B x.val y.val :=
    congrArg Subtype.val (nativeWordTable31_zcomp0 k K x y)
  have hd : ((T).hom B B).d (-1) (nativeConePrimitiveB31 k K f hf hC) =
      (T).id B - wordComp0_31 k K B A B x.val y.val := nativeConePrimitiveB31_d k K f hf hC
  change ((T).hom B B).d (-1) (-nativeConePrimitiveB31 k K f hf hC) =
    (T).m (zero_add (0:ℤ)) x.val y.val - (T).id B
  rw [map_neg,hd,hm,neg_sub]

def nativeConeCoherentInverse31 :
    Table.CoherentInverseData31 (wordZeroCycle31 k K f hf : (T).ZMap A B 0)
      (nativeConeInverseCycle31 k K f hf hC) :=
  Table.coherentInverseDataOfTwo31 (wordZeroCycle31 k K f hf)
    (nativeConeInverseCycle31 k K f hf hC) (nativeConePrimitiveA31 k K f hf hC)
    (-nativeConePrimitiveB31 k K f hf hC) (nativeConeCoherent_dA31 k K f hf hC)
    (nativeConeCoherent_dB31 k K f hf hC)

#print axioms nativeConeCoherentInverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
