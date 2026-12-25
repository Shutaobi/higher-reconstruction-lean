import HigherReconstruction.PaperJoins.Sec085IntrinsicRightCalculusFromActualRoofRefinement
import HigherReconstruction.PaperJoins.Sec085LiteralQChartFromActualSourceConventionDrinfeldVerdierFractions

/-! The old ordinary exact roof/refinement data imply right calculus
on the physical Hom-lifted *same* source's actual represented-cone
denominator family. The comparison is the proven oldLiftHZeroClass85
on each exact source arrow. No additional ordinary fractions input. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory PointRecovery.Morita
open TableHomLift31
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000
variable {k : Type u} [Field k] {O : Type (u+1)} {C V : Cat.{u} O}
variable [Enriched k C] (A : DG k C)

private def originalLiftedReadDown85 {X Y : Table.OriginalHZeroObj31 (liftTable A.chain.table)} (f : X ⟶ Y) :
    C.W X.val Y.val 0 :=
  let z := oldLiftHZeroClass85 A X.val Y.val f
  ⟨z.val,z.property⟩

private def originalLiftedReadUp85 {X Y : Table.OriginalHZeroObj31 (liftTable A.chain.table)} (a : C.W X.val Y.val 0) :
    X ⟶ Y :=
  originalSourceHZeroUpRead85 A a

private theorem originalLiftedReadDownUp85 {X Y : Table.OriginalHZeroObj31 (liftTable A.chain.table)} (a : C.W X.val Y.val 0) :
    originalLiftedReadDown85 A (originalLiftedReadUp85 A (X:=X) (Y:=Y) a) = a :=
  Subtype.ext (congrArg Subtype.val
    ((oldLiftHZeroClass85 A X.val Y.val).apply_symm_apply ⟨a.val,a.property⟩))

private theorem originalLiftedReadUpDown85 {X Y : Table.OriginalHZeroObj31 (liftTable A.chain.table)} (f : X ⟶ Y) :
    originalLiftedReadUp85 A (originalLiftedReadDown85 A f) = f :=
  (oldLiftHZeroClass85 A X.val Y.val).symm_apply_apply f

private theorem originalLiftedReadDownInjective85 {X Y : Table.OriginalHZeroObj31 (liftTable A.chain.table)} :
    Function.Injective (originalLiftedReadDown85 A (X:=X) (Y:=Y)) := by
  intro f g e
  exact (oldLiftHZeroClass85 A X.val Y.val).injective
    (Subtype.ext (congrArg Subtype.val e))

private theorem originalLiftedReadDownId85 (X : Table.OriginalHZeroObj31 (liftTable A.chain.table)) :
    (originalLiftedReadDown85 A (𝟙 X)).val = C.one X.val :=
  oldLiftHZeroClass_unit85 A X.val

private theorem originalLiftedReadDownComp85 {X Y Z : Table.OriginalHZeroObj31 (liftTable A.chain.table)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (originalLiftedReadDown85 A (f ≫ g)).val =
      C.mul (originalLiftedReadDown85 A f).val (originalLiftedReadDown85 A g).val :=
  oldLiftHZeroClass_comp85 A g f

private theorem originalLiftedReadDownDen85 (cc : A.ConeConvention) {X Y : Table.OriginalHZeroObj31 (liftTable A.chain.table)} (f : X ⟶ Y) :
    C.Den C.Intrinsic (originalLiftedReadDown85 A f).val ↔ (Table.drinfeld34RepresentedConeFamily31 (liftTable A.chain.table) C.Intrinsic) f := by
  have h := originalSourceDenToLiteralConeFamily85 A cc (originalLiftedReadDown85 A f)
  change _ ↔ (Table.drinfeld34RepresentedConeFamily31 (liftTable A.chain.table) C.Intrinsic) (originalLiftedReadUp85 A (X:=X) (Y:=Y) (originalLiftedReadDown85 A f)) at h
  rw [originalLiftedReadUpDown85] at h
  exact h

variable [Enriched k V] {W : DG k V} {q : Functor C V id}

/-- The exact chosen ordinary quotient, its actual roofs and its
actual common refinement suffice for right calculus on the physical
represented-cone denominator family. This neither chooses a second
quotient nor assumes that an unrelated morphism property localizes. -/
theorem actualLiteralDenRightCalculusFromSameOldQ85
    (v : Quotient A W q C.Intrinsic)
    (refineQ : CommonRefinement q C.Intrinsic)
    (cones : C.Cones) (cc : A.ConeConvention) :
    ((Table.drinfeld34RepresentedConeFamily31 (liftTable A.chain.table) C.Intrinsic)).HasRightCalculusOfFractions where
  id_mem X := by
    apply (originalLiftedReadDownDen85 A cc (𝟙 X)).mp
    rw [originalLiftedReadDownId85]
    exact den_one cones X.val
  comp_mem f g hf hg := by
    apply (originalLiftedReadDownDen85 A cc (f ≫ g)).mp
    rw [originalLiftedReadDownComp85]
    exact actualChosenQuotientDenComp85 v.roofs refineQ cones
      ((originalLiftedReadDownDen85 A cc f).mpr hf)
      ((originalLiftedReadDownDen85 A cc g).mpr hg)
  exists_rightFraction := by
    intro X Y φ
    let f := originalLiftedReadDown85 A φ.f
    let s := originalLiftedReadDown85 A φ.s
    have hs := (originalLiftedReadDownDen85 A cc φ.s).mpr φ.hs
    obtain ⟨T,t,a,ht,ha,eq⟩ := actualChosenQuotientSourceOre85
      v.roofs refineQ cones f.property hs
    have ht0 : t ∈ C.W T X.val 0 := by
      obtain ⟨_,_,_,tr,_⟩ := ht
      exact tr.ga
    let T₀ : Table.OriginalHZeroObj31 (liftTable A.chain.table) := ⟨T⟩
    let t₀ : T₀ ⟶ X := originalLiftedReadUp85 A ⟨t,ht0⟩
    let a₀ : T₀ ⟶ Y := originalLiftedReadUp85 A ⟨a,ha⟩
    have ht' : (originalLiftedReadDown85 A t₀).val = t :=
      congrArg Subtype.val (originalLiftedReadDownUp85 A (X:=T₀) (Y:=X) ⟨t,ht0⟩)
    have ha' : (originalLiftedReadDown85 A a₀).val = a :=
      congrArg Subtype.val (originalLiftedReadDownUp85 A (X:=T₀) (Y:=Y) ⟨a,ha⟩)
    have htR : (Table.drinfeld34RepresentedConeFamily31 (liftTable A.chain.table) C.Intrinsic) t₀ := (originalLiftedReadDownDen85 A cc t₀).mp (by rw [ht']; exact ht)
    refine ⟨MorphismProperty.RightFraction.mk t₀ htR a₀,?_⟩
    apply originalLiftedReadDownInjective85 A
    apply Subtype.ext
    rw [originalLiftedReadDownComp85,originalLiftedReadDownComp85,ht',ha']
    exact eq
  ext := by
    intro X Y Z f g s hs he
    have he₀ : (originalLiftedReadDown85 A (f ≫ s)).val =
        (originalLiftedReadDown85 A (g ≫ s)).val :=
      congrArg (fun z : X ⟶ Z => (originalLiftedReadDown85 A z).val) he
    rw [originalLiftedReadDownComp85,originalLiftedReadDownComp85] at he₀
    obtain ⟨T,t,ht,eq⟩ := actualChosenQuotientSourceCancel85 v.roofs refineQ cones
      (originalLiftedReadDown85 A f).property (originalLiftedReadDown85 A g).property
      ((originalLiftedReadDownDen85 A cc s).mpr hs) he₀
    have ht0 : t ∈ C.W T X.val 0 := by
      obtain ⟨_,_,_,tr,_⟩ := ht
      exact tr.ga
    let T₀ : Table.OriginalHZeroObj31 (liftTable A.chain.table) := ⟨T⟩
    let t₀ : T₀ ⟶ X := originalLiftedReadUp85 A ⟨t,ht0⟩
    have ht' : (originalLiftedReadDown85 A t₀).val = t :=
      congrArg Subtype.val (originalLiftedReadDownUp85 A (X:=T₀) (Y:=X) ⟨t,ht0⟩)
    have htR : (Table.drinfeld34RepresentedConeFamily31 (liftTable A.chain.table) C.Intrinsic) t₀ := (originalLiftedReadDownDen85 A cc t₀).mp (by rw [ht']; exact ht)
    refine ⟨T₀,t₀,htR,?_⟩
    apply originalLiftedReadDownInjective85 A
    apply Subtype.ext
    rw [originalLiftedReadDownComp85,originalLiftedReadDownComp85,ht']
    exact eq

#print axioms actualLiteralDenRightCalculusFromSameOldQ85
end HigherReconstruction.Periodic.Cat.DG
end
