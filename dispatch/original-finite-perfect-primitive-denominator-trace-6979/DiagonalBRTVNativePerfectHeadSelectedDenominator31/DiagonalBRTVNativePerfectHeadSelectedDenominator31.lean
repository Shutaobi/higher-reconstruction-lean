import HigherReconstruction.DiagonalBRTVNativeFinitePerfectHeads31

/-! Retain the elementary denominator used by the actual primitive head clearing.
Its target and map are the same literal cone and target inclusion as in
`nativePerfectHead_clear31`, before forgetting the perfect-cone witness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

/-- The literal target cone chosen in the primitive native perfect-head step. -/
def nativePerfectHeadSelectedTarget31 {Y : BoundedCoh R} (a : NativePerfectHead31 Y) :
    BoundedCoh R :=
  let f := ofChain (A:=a.source) (B:=Y) a.arrow
  NativeCone31.cone f.val f.property

/-- The original target inclusion of the original literal head cone. -/
def nativePerfectHeadSelectedDenominator31 {Y : BoundedCoh R}
    (a : NativePerfectHead31 Y) : Y ⟶ nativePerfectHeadSelectedTarget31 a :=
  let f := ofChain (A:=a.source) (B:=Y) a.arrow
  NativeCone31.perfectHeadDenominator31 f.val f.property

theorem nativePerfectHeadSelectedDenominator_kills31 {Y : BoundedCoh R}
    (a : NativePerfectHead31 Y) :
    (perfectCone31 R) (nativePerfectHeadSelectedDenominator31 a) ∧
      NativeHeadNull31 (a.arrow ≫ nativePerfectHeadSelectedDenominator31 a) := by
  let f := ofChain (A:=a.source) (B:=Y) a.arrow
  let Z := NativeCone31.cone f.val f.property
  let s : Y ⟶ Z := NativeCone31.perfectHeadDenominator31 f.val f.property
  change (perfectCone31 R) s ∧ NativeHeadNull31 (a.arrow ≫ s)
  obtain ⟨hs, b, hb⟩ := NativeCone31.perfectHeadDenominator_kills31 f.val f.property a.perfect
  refine ⟨hs, (nativeHeadNull_iff31 (a.arrow ≫ s)).2 ?_⟩
  refine ⟨b, hb.trans ?_⟩
  exact (ofChain_comp (A:=a.source) (B:=Y) (C:=Z) s a.arrow).symm

#print axioms nativePerfectHeadSelectedDenominator_kills31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
