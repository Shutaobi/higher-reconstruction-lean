import HigherReconstruction.DiagonalBRTVNativeWordRoofLeaves31
import HigherReconstruction.DiagonalBRTVNativeRightRoofCriterion31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! The two right-roof inputs for the actual 1595 native word projection.
Classes and boundaries here use the already existing WordHZero31, not
an intervening quotient. Raw equality is detected by the formerly
verified native K^b factor through the first localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
open DiagonalTower.NativeRightRoof
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R
local notation "Q" => qAc R ⋙ qPerf31 R
local notation "F" => wordImageAfterPerf31 k

theorem actualWordHZero_rightRoofCover31 : TargetRightRoofCover31 Q F := by
  intro A B x
  change WordHZero31 k K A B at x
  obtain ⟨z,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
  obtain ⟨C,s,hs,f,u,he⟩ := nativeClosedWord_has_zero_repr31 k A B z.val
    (LinearMap.mem_ker.mp z.property)
  refine ⟨C,s,f,hs,?_⟩
  have hsread : (wordImageAfterPerf31 k).map ((qAc R ⋙ qPerf31 R).map s) =
      (wordHZeroChainFunctor31 k K).map s := wordImageAfterPerf_map_native31 k s
  have hfread : (wordImageAfterPerf31 k).map ((qAc R ⋙ qPerf31 R).map f) =
      (wordHZeroChainFunctor31 k K).map f := wordImageAfterPerf_map_native31 k f
  rw [hsread, hfread]
  let s₀ := ofChain (A:=B) (B:=C) s
  let f₀ := ofChain (A:=A) (B:=C) f
  let a := wordZeroCycle31 k K s₀.val s₀.property
  let b := wordZeroCycle31 k K f₀.val f₀.property
  let l := wordCycleComp0_31 k K A B C a z
  change wordHZeroComp31 k K A B C (wordHZeroClass31 k K B C a)
      (wordHZeroClass31 k K A B z) = wordHZeroClass31 k K A C b
  rw [wordHZeroComp31_class]
  change wordHZeroClass31 k K A C l = wordHZeroClass31 k K A C b
  have hb : (l-b) = wordBoundaryInCycles0_31 k K A C u := by
    apply Subtype.ext
    change wordComp0_31 k K A B C (zeroWord k K s₀.val) z.val - zeroWord k K f₀.val =
      wordBoundaryRaw0_31 k K A C u
    have h : wordComp0_31 k K A B C (zeroWord k K s₀.val) z.val =
        zeroWord k K f₀.val + wordBoundaryRaw0_31 k K A C u := he
    rw [h]
    abel
  have hmem : l-b ∈ wordBoundaries0_31 k K A C := ⟨u,hb.symm⟩
  have hz : wordHZeroClass31 k K A C (l-b) = 0 :=
    (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A C)).mpr hmem
  change (wordBoundaries0_31 k K A C).mkQ (l-b) = 0 at hz
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem actualWordHZero_rawEqualityDetect31 : TargetRawEqualityDetect31 Q F := by
  intro A B f g h
  have hfread : (wordImageAfterPerf31 k).map ((qAc R ⋙ qPerf31 R).map f) =
      (wordHZeroChainFunctor31 k K).map f := wordImageAfterPerf_map_native31 k f
  have hgread : (wordImageAfterPerf31 k).map ((qAc R ⋙ qPerf31 R).map g) =
      (wordHZeroChainFunctor31 k K).map g := wordImageAfterPerf_map_native31 k g
  rw [hfread, hgread] at h
  let f₀ := ofChain (A:=A) (B:=B) f
  let g₀ := ofChain (A:=A) (B:=B) g
  let l := wordZeroCycle31 k K f₀.val f₀.property
  let r := wordZeroCycle31 k K g₀.val g₀.property
  have hz : wordHZeroClass31 k K A B (l-r) = 0 := by
    change (wordBoundaries0_31 k K A B).mkQ (l-r) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  have hmem : l-r ∈ wordBoundaries0_31 k K A B :=
    (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A B)).mp hz
  obtain ⟨u,hu⟩ := hmem
  have hu' : wordBoundaryRaw0_31 k K A B u = zeroWord k K f₀.val - zeroWord k K g₀.val :=
    congrArg Subtype.val hu
  let b := f₀.val - g₀.val
  have hb : delta 0 b = 0 := by
    change differential 0 (f₀.val-g₀.val) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (f₀.property.trans g₀.property.symm)
  let d : A ⟶ B := chainFromCycle b hb
  have hd : wordBoundaryRaw0_31 k K A B u = zeroWord k K (ofChain (A:=A) (B:=B) d).val :=
    hu'.trans (map_sub (wordIn k K 0 0) (ULift.up f₀.val) (ULift.up g₀.val)).symm
  obtain ⟨C,s,hs,hNull⟩ := nativeZeroWord_boundary_clears31 k d u hd
  obtain ⟨p,hp⟩ := (nativeHeadNull_iff31 (d ≫ s)).mp hNull
  have hsub : (ofChain (A:=A) (B:=C) (d ≫ s)).val =
      (ofChain (A:=A) (B:=C) (f ≫ s)).val - (ofChain (A:=A) (B:=C) (g ≫ s)).val := by
    funext i
    apply LinearMap.ext
    intro x
    let t := (ofChain (A:=B) (B:=C) s).val i
    change t (f₀.val i x - g₀.val i x) = t (f₀.val i x) - t (g₀.val i x)
    exact map_sub t _ _
  have hh : NativeHomotopy.homotopyRel R (f ≫ s) (g ≫ s) :=
    NativeMinus.nativeHomotopic_of_delta31 p (hp.trans hsub)
  have he : (Q).map (f ≫ s) = (Q).map (g ≫ s) :=
    congrArg (fun z => (qPerf31 R).map z) (NativeHomotopy.qAc_eq_of_nativeHomotopy hh)
  rw [CategoryTheory.Functor.map_comp Q,CategoryTheory.Functor.map_comp Q] at he
  letI : IsIso ((Q).map s) := hs
  exact (cancel_mono ((Q).map s)).mp he

#print axioms actualWordHZero_rightRoofCover31
#print axioms actualWordHZero_rawEqualityDetect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
