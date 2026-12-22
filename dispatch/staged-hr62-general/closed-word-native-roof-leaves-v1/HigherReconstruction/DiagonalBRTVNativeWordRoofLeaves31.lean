import HigherReconstruction.DiagonalBRTVNativeWordLengthReduction31

/-! Two H⁰ consequences of the actual word-length induction. Every
closed word has a literal roof after clearing its positive lengths;
an original chain arrow that becomes a word boundary is killed by a
literal denominator already in its native homotopy category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

theorem nativeZeroWord_inj31 (A B : BoundedCoh R) (p : ℤ) :
    Function.Injective (zeroWord k K (A:=A) (B:=B) (q:=p)) := by
  intro f g h
  have hh := congrArg (nativeWordTop31 k K A B p 0) h
  change nativeWordTop31 k K A B p 0 (wordIn k K 0 p (ULift.up f)) =
    nativeWordTop31 k K A B p 0 (wordIn k K 0 p (ULift.up g)) at hh
  rw [nativeWordTop_same31,nativeWordTop_same31] at hh
  exact congrArg ULift.down hh

theorem nativeClosedWord_has_zero_repr31 (A B : BoundedCoh R) (x : Word k K A B 0)
    (hx : wordD31 k K 0 x = 0) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
        ∃ (f : A ⟶ C) (u : Word k K A C (-1)),
          nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val 0 x =
            zeroWord k K (ofChain (A:=A) (B:=C) f).val + wordD31 k K (-1) u := by
  have h₀ : wordD31 k K 0 x ∈ nativeWordWindow31 k K A B (0+1) 0 := by
    rw [hx]
    exact Submodule.zero_mem _
  obtain ⟨C,s,hs,z,u,he⟩ := nativeWord_reduce31 k A B (-1) x h₀
  cases z with
  | up f =>
    let g := ofChain (A:=B) (B:=C) s
    have hh := congrArg (wordD31 k K (A:=A) (B:=C) 0) he
    have hu : wordD31 k K 0 (wordD31 k K (-1) u) = 0 :=
      LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=C) (-1)) u
    rw [nativeZeroPostWord_d31 k K g.val g.property,hx,map_zero,map_add,hu,add_zero] at hh
    have hf : delta 0 f = 0 := by
      have ht : wordD31 k K 0 (zeroWord k K f) = 0 := hh.symm
      rw [zeroWord31_d] at ht
      apply nativeZeroWord_inj31 k A C (0+1)
      exact ht.trans (show zeroWord k K (0 : Homogeneous A C (0+1)) = 0 from
        map_zero (wordIn k K (A:=A) (B:=C) 0 (0+1))).symm
    exact ⟨C,s,hs,chainFromCycle f hf,u,he⟩

theorem nativeZeroWord_boundary_clears31 {A B : BoundedCoh R} (f : A ⟶ B)
    (u : Word k K A B (-1))
    (hu : wordD31 k K (-1) u = zeroWord k K (ofChain (A:=A) (B:=B) f).val) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧ NativeHeadNull31 (f ≫ s) := by
  have h₀ : wordD31 k K (-1) u ∈ nativeWordWindow31 k K A B 0 0 := by
    rw [hu]
    exact nativeWordWindow_in31 k K A B 0 0 _
  obtain ⟨C,s,hs,z,w,he⟩ := nativeWord_reduce31 k A B (-2) u h₀
  cases z with
  | up a =>
    let g := ofChain (A:=B) (B:=C) s
    let f₀ := ofChain (A:=A) (B:=B) f
    have hh := congrArg (wordD31 k K (A:=A) (B:=C) (-1)) he
    have hw : wordD31 k K (-1) (wordD31 k K (-2) w) = 0 :=
      LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=C) (-2)) w
    rw [nativeZeroPostWord_d31 k K g.val g.property,hu,map_add,hw,add_zero] at hh
    change coneWordComp31 k K (add_zero (0:ℤ)) (zeroWord k K g.val) (zeroWord k K f₀.val) =
      wordD31 k K (-1) (zeroWord k K a) at hh
    rw [coneWordComp31_zeroWords,nativeHeadRegrade_self31,zeroWord31_d] at hh
    have ha : delta (-1) a = compose g.val f₀.val :=
      (nativeZeroWord_inj31 k A C 0 hh).symm
    exact ⟨C,s,hs,(nativeHeadNull_iff31 (f ≫ s)).2
      ⟨a,ha.trans (ofChain_comp (A:=A) (B:=B) (C:=C) s f).symm⟩⟩

#print axioms nativeZeroWord_inj31
#print axioms nativeClosedWord_has_zero_repr31
#print axioms nativeZeroWord_boundary_clears31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
