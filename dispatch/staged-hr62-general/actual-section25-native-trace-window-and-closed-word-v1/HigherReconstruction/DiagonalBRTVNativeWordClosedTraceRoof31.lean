import HigherReconstruction.DiagonalBRTVNativeWordRoofLeaves31
import HigherReconstruction.DiagonalBRTVNativeWordLengthReductionTrace31

/-! The original closed zero-word representative, on the exact traced raw denominator and the same degree minus one boundary. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

private theorem wordTraceRoofDegree_refl31 {A B : BoundedCoh R} {p : ℤ} (e : p=p)
    (x : Word k K A B p) : concatWordTransport31 k K e x = x := by
  cases e
  rfl

private theorem wordTraceRoofD_transportBoundary31 {A B : BoundedCoh R} {p q : ℤ} (e : q+1=p)
    (x : Word k K A B q) :
    wordD31 k K p (concatWordTransport31 k K e (wordD31 k K q x)) = 0 := by
  cases e
  exact LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=B) q) x

private theorem nativeWord_reduceTrace_atGrade31 (A B : BoundedCoh R) {p q : ℤ} (e : q+1=p)
    (x : Word k K A B p) (hd : wordD31 k K p x ∈ nativeWordWindow31 k K A B (p+1) 0) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      NativePerfectConeTrace31 R s ∧
      ∃ (z : (block k K A 0 C p : Type (u+1))) (u : Word k K A C q),
        nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val p x =
          wordIn k K 0 p z + concatWordTransport31 k K e (wordD31 k K q u) := by
  cases e
  simpa only [wordTraceRoofDegree_refl31] using nativeWord_reduceTrace31 k A B q x hd

theorem nativeClosedWord_has_zero_trace_repr31 (A B : BoundedCoh R) (x : Word k K A B 0)
    (hx : wordD31 k K 0 x = 0) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      NativePerfectConeTrace31 R s ∧
        ∃ (f : A ⟶ C) (u : Word k K A C (-1)),
          nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val 0 x =
            zeroWord k K (ofChain (A:=A) (B:=C) f).val + wordBoundaryRaw0_31 k K A C u := by
  let e : (-1:ℤ)+1=0 := by decide
  have h₀ : wordD31 k K 0 x ∈ nativeWordWindow31 k K A B (0+1) 0 := by
    rw [hx]
    exact Submodule.zero_mem _
  obtain ⟨C,s,hs,z,u,he⟩ := nativeWord_reduceTrace_atGrade31 k A B e x h₀
  cases z with
  | up f =>
    let g := ofChain (A:=B) (B:=C) s
    have hh := congrArg (wordD31 k K (A:=A) (B:=C) 0) he
    have hu := wordTraceRoofD_transportBoundary31 k (A:=A) (B:=C) e u
    rw [nativeZeroPostWord_d31 k K g.val g.property,hx,map_zero,map_add,hu,add_zero] at hh
    have hf : delta 0 f = 0 := by
      have ht : wordD31 k K 0 (zeroWord k K f) = 0 := hh.symm
      rw [zeroWord31_d] at ht
      apply nativeZeroWord_inj31 k A C (0+1)
      exact ht.trans (show zeroWord k K (0 : Homogeneous A C (0+1)) = 0 from
        map_zero (wordIn k K (A:=A) (B:=C) 0 (0+1))).symm
    exact ⟨C,s,hs,chainFromCycle f hf,u,he⟩

#print axioms nativeClosedWord_has_zero_trace_repr31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
