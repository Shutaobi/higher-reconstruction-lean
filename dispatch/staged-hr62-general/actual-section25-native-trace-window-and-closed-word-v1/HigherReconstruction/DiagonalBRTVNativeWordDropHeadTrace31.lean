import HigherReconstruction.DiagonalBRTVNativeWordDropHead31
import HigherReconstruction.DiagonalBRTVNativeClosedHeadBlockPostBoundaryTrace31

/-! Exact top window drop, with the same lower signed merge and the raw denominator trace. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

theorem nativeWordWindow_dropHeadTrace31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (x : Word k K A B (q+1)) (hx : x ∈ nativeWordWindow31 k K A B (q+1) (n+1))
    (hd : wordD31 k K (q+1) x ∈ nativeWordWindow31 k K A B ((q+1)+1) n) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      NativePerfectConeTrace31 R s ∧
      ∃ (l : Word k K A C (q+1)), l ∈ nativeWordWindow31 k K A C (q+1) n ∧
        ∃ u : Word k K A C q,
          nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val (q+1) x =
            l + wordD31 k K q u := by
  obtain ⟨l,z,hl,hx',hz⟩ := nativeWordWindow_head31 k K A B (q+1) n x hx hd
  obtain ⟨C,s,hs,v,hv⟩ := nativeClosedHeadBlock_postBoundaryTrace31 k A B n q z hz
  let g := ofChain (A:=B) (B:=C) s
  let w := wordIn k K (A:=A) (B:=C) n (q+1) (mergeN k K A n C q v)
  refine ⟨C,s,hs,nativeZeroPostWord31 k K g.val (q+1) l - w, ?_,
    wordIn k K (n+1) q v, ?_⟩
  · exact Submodule.sub_mem _ (nativeWordWindow_post31 k K g.val (q+1) n l hl)
      (nativeWordWindow_in31 k K A C (q+1) n _)
  · rw [hx', map_add,nativeZeroPostWord_in31,← hv,wordD31_wordIn_succ]
    change nativeZeroPostWord31 k K g.val (q+1) l +
        wordIn k K (n+1) (q+1) (internalN k K A (n+1) C q v) =
      (nativeZeroPostWord31 k K g.val (q+1) l - w) +
        (wordIn k K (n+1) (q+1) (internalN k K A (n+1) C q v) + w)
    abel

#print axioms nativeWordWindow_dropHeadTrace31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
