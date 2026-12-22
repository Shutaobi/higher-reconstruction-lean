import HigherReconstruction.DiagonalBRTVNativeFinitePerfectGradedHeads31
import HigherReconstruction.DiagonalBRTVNativeFinitePerfectHeadsTrace31

/-! Keep the actual elementary perfect-cone trace while restoring the same graded head primitive without any change of signs or source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem nativeFinitePerfectGradedHeads_clearTrace31 (n : ℕ) (Y : BoundedCoh R)
    (heads : Fin n → NativePerfectGradedHead31 Y) :
    ∃ (Z : BoundedCoh R) (s : Y ⟶ Z),
      NativePerfectConeTrace31 R s ∧
      ∀ i : Fin n, ∃ h : Homogeneous (heads i).source Z ((heads i).degree-1),
        regrade (show ((heads i).degree-1)+1=(heads i).degree by omega)
          (delta ((heads i).degree-1) h) =
        regrade (add_zero (heads i).degree)
          (compose (ofChain (A:=Y) (B:=Z) s).val (heads i).arrow) := by
  obtain ⟨Z,s,hs,hClear⟩ := nativeFinitePerfectHeads_clearTrace31 n Y
    (fun j => nativePerfectGradedHead_asZero31 (heads j))
  refine ⟨Z,s,hs,?_⟩
  intro i
  let f := heads i
  let f₀ := nativePerfectGradedHead_asZero31 f
  obtain ⟨a,ha⟩ := (nativeHeadNull_iff31 (f₀.arrow ≫ s)).mp (hClear i)
  have ha' : delta (-1) a = compose (ofChain (A:=Y) (B:=Z) s).val
      (nativeHeadAsDegreeZero31 f.arrow) :=
    ha.trans (ofChain_comp (A:=f₀.source) (B:=Y) (C:=Z) s f₀.arrow)
  exact nativeHeadFromZeroPrimitive31 (ofChain (A:=Y) (B:=Z) s).val f.arrow a ha'

#print axioms nativeFinitePerfectGradedHeads_clearTrace31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
