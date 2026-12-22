import HigherReconstruction.DiagonalBRTVNativeWordDropHead31

/-! Repeated top elimination clears *every* positive length after one
composite native denominator. The conclusion is on actual words,
before quotienting or identifying with the old singularity model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

private theorem nativeZeroPostWord_id31 (A B : BoundedCoh R) (p : ℤ) (x : Word k K A B p) :
    nativeZeroPostWord31 k K (ofChain (A:=B) (B:=B) (𝟙 B)).val p x = x :=
  coneWordComp31_id_left k K (add_zero p) x

private theorem nativeZeroPostWord_comp31 (A B C E : BoundedCoh R)
    (s : B ⟶ C) (t : C ⟶ E) (p : ℤ) (x : Word k K A B p) :
    nativeZeroPostWord31 k K (ofChain (A:=B) (B:=E) (s ≫ t)).val p x =
      nativeZeroPostWord31 k K (ofChain (A:=C) (B:=E) t).val p
        (nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val p x) := by
  let s₀ := (ofChain (A:=B) (B:=C) s).val
  let t₀ := (ofChain (A:=C) (B:=E) t).val
  have hst : (ofChain (A:=B) (B:=E) (s ≫ t)).val = compose t₀ s₀ :=
    ofChain_comp t s
  rw [hst]
  have h := coneWordComp31_assoc k K (add_zero (0:ℤ)) (add_zero p) (add_zero p) (add_zero p)
    (zeroWord k K t₀) (zeroWord k K s₀) x
  rw [coneWordComp31_zeroWords,nativeHeadRegrade_self31] at h
  exact h

theorem nativeWordWindow_reduce31 (A : BoundedCoh R) (q : ℤ) (n : ℕ) :
    ∀ (B : BoundedCoh R) (x : Word k K A B (q+1)),
      x ∈ nativeWordWindow31 k K A B (q+1) n →
      wordD31 k K (q+1) x ∈ nativeWordWindow31 k K A B ((q+1)+1) 0 →
      ∃ (C : BoundedCoh R) (s : B ⟶ C),
        IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
        ∃ (z : (block k K A 0 C (q+1) : Type (u+1))) (u : Word k K A C q),
          nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val (q+1) x =
            wordIn k K 0 (q+1) z + wordD31 k K q u := by
  induction n with
  | zero =>
      intro B x hx _
      obtain ⟨z,rfl⟩ := hx
      refine ⟨B,𝟙 B,?_ ,z,0,?_⟩
      · rw [CategoryTheory.Functor.map_id (qAc R ⋙ qPerf31 R)]
        infer_instance
      · rw [nativeZeroPostWord_id31,map_zero,add_zero]
  | succ n ih =>
      intro B x hx hd
      obtain ⟨C,s,hs,l,hl,u,h₀⟩ := nativeWordWindow_dropHead31 k A B n q x hx
        (nativeWordWindow_mono31 k K A B ((q+1)+1) (Nat.zero_le n) hd)
      let g := ofChain (A:=B) (B:=C) s
      have hh := congrArg (wordD31 k K (A:=A) (B:=C) (q+1)) h₀
      have hh' : wordD31 k K (q+1) (wordD31 k K q u) = 0 :=
        LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=C) q) u
      rw [nativeZeroPostWord_d31 k K g.val g.property,map_add,hh',add_zero] at hh
      have hdl : wordD31 k K (q+1) l ∈ nativeWordWindow31 k K A C ((q+1)+1) 0 := by
        rw [← hh]
        exact nativeWordWindow_post31 k K g.val ((q+1)+1) 0 _ hd
      obtain ⟨E,t,ht,z,v,h₁⟩ := ih C l hl hdl
      let g' := ofChain (A:=C) (B:=E) t
      letI : IsIso ((qAc R ⋙ qPerf31 R).map s) := hs
      letI : IsIso ((qAc R ⋙ qPerf31 R).map t) := ht
      refine ⟨E,s ≫ t,?_,z,v + nativeZeroPostWord31 k K g'.val q u,?_⟩
      · rw [CategoryTheory.Functor.map_comp (qAc R ⋙ qPerf31 R)]
        infer_instance
      · rw [nativeZeroPostWord_comp31,h₀,map_add,h₁,
          ← nativeZeroPostWord_d31 k K g'.val g'.property,map_add]
        abel

theorem nativeWord_reduce31 (A B : BoundedCoh R) (q : ℤ) (x : Word k K A B (q+1))
    (hd : wordD31 k K (q+1) x ∈ nativeWordWindow31 k K A B ((q+1)+1) 0) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
      ∃ (z : (block k K A 0 C (q+1) : Type (u+1))) (u : Word k K A C q),
        nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val (q+1) x =
          wordIn k K 0 (q+1) z + wordD31 k K q u := by
  obtain ⟨n,hn⟩ := nativeWordWindow_exists31 k K A B (q+1) x
  exact nativeWordWindow_reduce31 k A q n B x hn hd

#print axioms nativeWordWindow_reduce31
#print axioms nativeWord_reduce31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
