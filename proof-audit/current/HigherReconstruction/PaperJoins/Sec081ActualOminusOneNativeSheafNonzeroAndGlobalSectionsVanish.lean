import HigherReconstruction.PaperJoins.Sec081ActualMarkedP1OminusOneOnItsTwoNativeChartsHasNoCechCohomology
import HigherReconstruction.PaperJoins.Sec081OriginalGlobalEndPushThroughActualCentralSurface
import HROriginalKMMarkedP1BaseChange

/-! The same sheaf on the actual standard marked projective line.
These frames are the two affine trivializations and the actual
O(-1) overlap formula, not an assumed acyclic sheaf. Zero global
sections and nonzero identity now follow by the actual sheaf axiom
and the previous literal Čech calculation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5ActualAffine
universe u
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
variable (K : Type u) [Field K]
local instance originalP1ChartOpen81 (b : Bool) : IsOpenImmersion (lineInclude K b) :=
  lineInclude_isOpen K b

private abbrev posOpen81 := (lineInclude K false).opensRange
private abbrev negOpen81 := (lineInclude K true).opensRange
private abbrev overlapOpen81 := posOpen81 K ⊓ negOpen81 K

/-- Actual trivializations of the same geometric line bundle;
the second transition is exactly x⁻¹. The type of L is the same
marked standard P¹ used in original exceptional-component maps. -/
structure ActualMarkedP1MinusOneFrames81 (L : (markedP1 K).Modules) where
  left : chartSections (posOpen81 K) L ≃+ LineAffineRing K
  right : chartSections (negOpen81 K) L ≃+ LineAffineRing K
  common : chartSections (overlapOpen81 K) L ≃+ LineCommonRing K
  leftRead : ∀ x, common (L.val.map (homOfLE
    (show overlapOpen81 K≤posOpen81 K from inf_le_left)).op x)=lineCommonRead K (left x)
  rightRead : ∀ x, common (L.val.map (homOfLE
    (show overlapOpen81 K≤negOpen81 K from inf_le_right)).op x)=lineCommonInv K * lineOtherRead K (right x)

variable {L : (markedP1 K).Modules} (F : ActualMarkedP1MinusOneFrames81 K L)

include F in
theorem actualMarkedP1MinusOneSheafIsNonzero81 : ¬ IsZero L := by
  intro zero
  have z : (𝟙 L : L⟶L)=0 := zero.eq_of_src _ _
  have ev := congrArg (fun f : L⟶L => (f.val.app (op (posOpen81 K))).hom (F.left.symm 1)) z
  have h : F.left.symm 1=(0:chartSections (posOpen81 K) L) := ev
  have h' : (1 : LineAffineRing K)=0 := by
    simpa only [F.left.apply_symm_apply,map_zero] using congrArg F.left h
  exact (actualMarkedP1OminusOneLocalFrameNonzero81 K).1 h'

private theorem originalMinusOneSectionsAgreeOnActualMeet81
    (x : chartSections (⊤ : (markedP1 K).Opens) L) :
    L.val.map (homOfLE (show overlapOpen81 K≤posOpen81 K from inf_le_left)).op
        (L.val.map (homOfLE (le_top : posOpen81 K≤⊤)).op x) =
    L.val.map (homOfLE (show overlapOpen81 K≤negOpen81 K from inf_le_right)).op
        (L.val.map (homOfLE (le_top : negOpen81 K≤⊤)).op x) := by
  let P := L.val.presheaf
  let a := (homOfLE (le_top : posOpen81 K≤⊤)).op
  let b := (homOfLE (show overlapOpen81 K≤posOpen81 K from inf_le_left)).op
  let c := (homOfLE (le_top : negOpen81 K≤⊤)).op
  let d := (homOfLE (show overlapOpen81 K≤negOpen81 K from inf_le_right)).op
  change (P.map b).hom ((P.map a).hom x)=(P.map d).hom ((P.map c).hom x)
  have eq : a≫b=c≫d := Subsingleton.elim _ _
  let eval (g : P.obj (op (⊤ : (markedP1 K).Opens)) ⟶ P.obj (op (overlapOpen81 K))) :=
    g.hom x
  calc
    _ = (P.map (a≫b)).hom x := (congrArg eval (P.map_comp a b)).symm
    _ = (P.map (c≫d)).hom x := congrArg (fun g => (P.map g).hom x) eq
    _ = _ := congrArg eval (P.map_comp c d)

include F in
theorem actualMarkedP1MinusOneGlobalSectionsVanish81 :
    Subsingleton (chartSections (⊤ : (markedP1 K).Opens) L) := by
  have zero (x : chartSections (⊤ : (markedP1 K).Opens) L) : x=0 := by
    let x₀ := L.val.map (homOfLE (le_top : posOpen81 K≤⊤)).op x
    let x₁ := L.val.map (homOfLE (le_top : negOpen81 K≤⊤)).op x
    have same : L.val.map (homOfLE (show overlapOpen81 K≤posOpen81 K from inf_le_left)).op x₀ =
        L.val.map (homOfLE (show overlapOpen81 K≤negOpen81 K from inf_le_right)).op x₁ :=
      originalMinusOneSectionsAgreeOnActualMeet81 K x
    have h : actualMarkedP1OminusOneCech81 K (F.left x₀,F.right x₁)=0 := by
      change lineCommonRead K (F.left x₀)-lineCommonInv K*lineOtherRead K (F.right x₁)=0
      rw [←F.leftRead,←F.rightRead,same,sub_self]
    have h0 : actualMarkedP1OminusOneCech81 K (0,0)=0 := by
      simp [actualMarkedP1OminusOneCech81]
    have eq := (actualMarkedP1OminusOneCechBijective81 K).injective (h.trans h0.symm)
    have left0 : x₀=0 := F.left.injective
      ((congrArg Prod.fst eq).trans F.left.map_zero.symm)
    have right0 : x₁=0 := F.right.injective
      ((congrArg Prod.snd eq).trans F.right.map_zero.symm)
    let U : Bool→(markedP1 K).Opens := fun b => (lineInclude K b).opensRange
    have cover : (⨆ b,U b)=⊤ := (markedP1StdCover K).iSup_opensRange
    let z (b : Bool) : chartSections (U b) L := 0
    have compatible : TopCat.Presheaf.IsCompatible L.val.presheaf U z := by
      intro b c
      simp [z]
    let SG : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (markedP1 K)) := ⟨L.val.presheaf,L.isSheaf⟩
    obtain ⟨y,hy,uniq⟩ := SG.existsUnique_gluing' U ⊤
      (fun b => homOfLE (le_top : U b≤⊤)) cover.ge z compatible
    have hx : ∀ b, L.val.map (homOfLE (le_top : U b≤⊤)).op x=z b := by
      intro b
      cases b
      · exact left0
      · exact right0
    have hz : ∀ b, L.val.map (homOfLE (le_top : U b≤⊤)).op (0 : chartSections (⊤ : (markedP1 K).Opens) L)=z b := by
      intro b
      simp [z]
    exact (uniq _ hx).trans (uniq _ hz).symm
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

#print axioms actualMarkedP1MinusOneSheafIsNonzero81
#print axioms actualMarkedP1MinusOneGlobalSectionsVanish81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
