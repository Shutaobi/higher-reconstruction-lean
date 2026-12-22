import HigherReconstruction.DiagonalBRTVNativeWordLengthReduction31

/-! Pass from the actual length reduction to the standard degree-zero
word representatives. The degree transports are explicit and use
the same wordBoundaryRaw0_31 as the existing quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

private theorem wordRoofDegree_refl31 {A B : BoundedCoh R} {p : ℤ} (e : p=p)
    (x : Word k K A B p) : concatWordTransport31 k K e x = x := by
  cases e
  rfl

private theorem wordRoofWindow_transport31 {A B : BoundedCoh R} {p q : ℤ} (e : p=q)
    (n : ℕ) (x : Word k K A B p) :
    concatWordTransport31 k K e x ∈ nativeWordWindow31 k K A B q n ↔
      x ∈ nativeWordWindow31 k K A B p n := by
  cases e
  rfl

private theorem wordRoofD_transportBoundary31 {A B : BoundedCoh R} {p q : ℤ} (e : q+1=p)
    (x : Word k K A B q) :
    wordD31 k K p (concatWordTransport31 k K e (wordD31 k K q x)) = 0 := by
  cases e
  exact LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=B) q) x

private theorem wordRoofZero_transport31 {A B : BoundedCoh R} {p q : ℤ} (e : p=q)
    (x : Homogeneous A B p) :
    concatWordTransport31 k K e (zeroWord k K x) = zeroWord k K (regrade e x) := by
  cases e
  exact congrArg (zeroWord k K) (nativeHeadRegrade_self31 rfl x).symm

private theorem wordRoofPost_transport31 {A B C : BoundedCoh R} {p q : ℤ} (e : p=q)
    (s : Homogeneous B C 0) (x : Word k K A B p) :
    concatWordTransport31 k K e (nativeZeroPostWord31 k K s p x) =
      nativeZeroPostWord31 k K s q (concatWordTransport31 k K e x) := by
  cases e
  rfl

private theorem wordRoofBoundary_post31 {A B C : BoundedCoh R}
    (s : Homogeneous B C 0) (hs : delta 0 s = 0) (u : Word k K A B (-1)) :
    wordBoundaryRaw0_31 k K A C (nativeZeroPostWord31 k K s (-1) u) =
      nativeZeroPostWord31 k K s 0 (wordBoundaryRaw0_31 k K A B u) := by
  let e : (-1:ℤ)+1=0 := by decide
  change concatWordTransport31 k K e (wordD31 k K (-1) (nativeZeroPostWord31 k K s (-1) u)) =
    nativeZeroPostWord31 k K s 0 (concatWordTransport31 k K e (wordD31 k K (-1) u))
  rw [nativeZeroPostWord_d31 k K s hs,wordRoofPost_transport31 k e]

private theorem nativeWord_reduce_atGrade31 (A B : BoundedCoh R) {p q : ℤ} (e : q+1=p)
    (x : Word k K A B p) (hd : wordD31 k K p x ∈ nativeWordWindow31 k K A B (p+1) 0) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
      ∃ (z : (block k K A 0 C p : Type (u+1))) (u : Word k K A C q),
        nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val p x =
          wordIn k K 0 p z + concatWordTransport31 k K e (wordD31 k K q u) := by
  cases e
  simpa only [wordRoofDegree_refl31] using nativeWord_reduce31 k A B q x hd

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
            zeroWord k K (ofChain (A:=A) (B:=C) f).val + wordBoundaryRaw0_31 k K A C u := by
  let e : (-1:ℤ)+1=0 := by decide
  have h₀ : wordD31 k K 0 x ∈ nativeWordWindow31 k K A B (0+1) 0 := by
    rw [hx]
    exact Submodule.zero_mem _
  obtain ⟨C,s,hs,z,u,he⟩ := nativeWord_reduce_atGrade31 k A B e x h₀
  cases z with
  | up f =>
    let g := ofChain (A:=B) (B:=C) s
    have hh := congrArg (wordD31 k K (A:=A) (B:=C) 0) he
    have hu := wordRoofD_transportBoundary31 k (A:=A) (B:=C) e u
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
    (hu : wordBoundaryRaw0_31 k K A B u = zeroWord k K (ofChain (A:=A) (B:=B) f).val) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧ NativeHeadNull31 (f ≫ s) := by
  let e : (-2:ℤ)+1=(-1) := by decide
  let e₀ : (-1:ℤ)+1=0 := by decide
  have h₀ : wordD31 k K (-1) u ∈ nativeWordWindow31 k K A B ((-1)+1) 0 := by
    apply (wordRoofWindow_transport31 k e₀ 0 _).mp
    change wordBoundaryRaw0_31 k K A B u ∈ nativeWordWindow31 k K A B 0 0
    rw [hu]
    exact nativeWordWindow_in31 k K A B 0 0 _
  obtain ⟨C,s,hs,z,w,he⟩ := nativeWord_reduce_atGrade31 k A B e u h₀
  cases z with
  | up a =>
    let g := ofChain (A:=B) (B:=C) s
    let f₀ := ofChain (A:=A) (B:=B) f
    have hh := congrArg (wordBoundaryRaw0_31 k K A C) he
    have hw : wordBoundaryRaw0_31 k K A C (concatWordTransport31 k K e (wordD31 k K (-2) w)) = 0 := by
      change concatWordTransport31 k K e₀
        (wordD31 k K (-1) (concatWordTransport31 k K e (wordD31 k K (-2) w))) = 0
      rw [wordRoofD_transportBoundary31 k e w,map_zero]
    rw [wordRoofBoundary_post31 k g.val g.property,hu,map_add,hw,add_zero] at hh
    change coneWordComp31 k K (add_zero (0:ℤ)) (zeroWord k K g.val) (zeroWord k K f₀.val) =
      concatWordTransport31 k K e₀ (wordD31 k K (-1) (zeroWord k K a)) at hh
    rw [coneWordComp31_zeroWords,nativeHeadRegrade_self31,zeroWord31_d,wordRoofZero_transport31 k e₀] at hh
    have ha₀ : regrade e₀ (delta (-1) a) = compose g.val f₀.val :=
      (nativeZeroWord_inj31 k A C 0 hh).symm
    have ha : delta (-1) a = compose g.val f₀.val :=
      (nativeHeadRegrade_self31 e₀ (delta (-1) a)).symm.trans ha₀
    exact ⟨C,s,hs,(nativeHeadNull_iff31 (f ≫ s)).2
      ⟨a,ha.trans (ofChain_comp (A:=A) (B:=B) (C:=C) s f).symm⟩⟩

#print axioms nativeZeroWord_inj31
#print axioms nativeClosedWord_has_zero_repr31
#print axioms nativeZeroWord_boundary_clears31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
