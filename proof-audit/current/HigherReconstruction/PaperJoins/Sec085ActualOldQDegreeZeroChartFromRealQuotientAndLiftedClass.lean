import HigherReconstruction.PaperJoins.Sec085QChartSameIngressDegreeZeroRoofComparison
import HigherReconstruction.DiagonalPeriodMatch
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! The old chosen W is read on its literal Hom-lifted chain table.
Its actual q, degree-zero roof calculus and common refinement give a
roof chart on the *same source*, even though free Drinfeld word Hom
lives one universe higher. No equality of small and large carriers
and no pretriangulatedness of arbitrary W is presumed. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory PointRecovery.Morita
open TableHomLift31
universe u v
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k] {O : Type v}
variable {C V : Cat.{u} O} [Enriched k C] [Enriched k V]
variable (W : DG k V) (X Y : O)

def oldLiftHZeroClass85 : (liftTable W.chain.table).Hom X Y 0 ≃ₗ[k] V.space k X Y 0 :=
  (liftHZeroEquiv31 W.chain.table X Y).symm.trans (W.zeroClass X Y)

theorem oldLiftHZeroClass_unit85 :
    (oldLiftHZeroClass85 W X X ((liftTable W.chain.table).ident X)).val = V.one X := by
  change (W.zeroClass X X ((liftHZeroEquiv31 W.chain.table X X).symm
    ((liftTable W.chain.table).ident X))).val = _
  rw [← liftHGrade_ident31 W.chain.table X]
  exact W.unitClass X

theorem oldLiftHZeroClass_comp85 {X Y Z : O}
    (g : (liftTable W.chain.table).Hom Y Z 0) (f : (liftTable W.chain.table).Hom X Y 0) :
    (oldLiftHZeroClass85 W X Z ((liftTable W.chain.table).comp (zero_add (0:ℤ)) g f)).val =
      V.mul (oldLiftHZeroClass85 W X Y f).val (oldLiftHZeroClass85 W Y Z g).val := by
  let A := W.chain.table
  let a := (liftHZeroEquiv31 A X Y).symm f
  let b := (liftHZeroEquiv31 A Y Z).symm g
  have he : (liftHZeroEquiv31 A X Z).symm
      ((liftTable A).comp (zero_add (0:ℤ)) g f) = A.comp (zero_add (0:ℤ)) b a := by
    apply (liftHZeroEquiv31 A X Z).injective
    rw [LinearEquiv.apply_symm_apply,liftHZeroEquiv31_comp]
    change _ = (liftTable A).comp (zero_add (0:ℤ))
      ((liftHZeroEquiv31 A Y Z) ((liftHZeroEquiv31 A Y Z).symm g))
      ((liftHZeroEquiv31 A X Y) ((liftHZeroEquiv31 A X Y).symm f))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change (W.zeroClass X Z ((liftHZeroEquiv31 A X Z).symm
    ((liftTable A).comp (zero_add (0:ℤ)) g f))).val = _
  rw [he]
  exact W.composeClass b a

variable {W} {q : Functor C V id}
local notation "T" => liftTable W.chain.table
local notation "Obj" => fun A : O => (Table.OriginalHZeroObj31.mk A : Table.OriginalHZeroObj31 (T))

def oldLiftHZeroQuotientRead85 {X Y : O} (a : C.W X Y 0) : (T).Hom X Y 0 :=
  (oldLiftHZeroClass85 W X Y).symm ⟨q.map a.val,q.grade a.property⟩

omit [Enriched k C] in
theorem oldLiftHZeroQuotientRead_val85 {X Y : O} (a : C.W X Y 0) :
    (oldLiftHZeroClass85 W X Y (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) a)).val =
      q.map a.val :=
  congrArg Subtype.val ((oldLiftHZeroClass85 W X Y).apply_symm_apply
    ⟨q.map a.val,q.grade a.property⟩)

def oldLiftHZeroQuotientChart85 (r : RoofCalculus q C.Intrinsic) :
    OriginalHZeroRoofChart85 C (Obj) where
  read := oldLiftHZeroQuotientRead85 (W:=W) (q:=q)
  comp {X Y Z} a b := by
    apply (oldLiftHZeroClass85 W X Z).injective
    apply Subtype.ext
    change (oldLiftHZeroClass85 W X Z (oldLiftHZeroQuotientRead85
      (W:=W) (q:=q) (zeroCompOf85 C a b))).val =
      (oldLiftHZeroClass85 W X Z ((T).comp (zero_add (0:ℤ))
      (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) b)
      (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) a))).val
    rw [oldLiftHZeroQuotientRead_val85,oldLiftHZeroClass_comp85,
      oldLiftHZeroQuotientRead_val85,oldLiftHZeroQuotientRead_val85]
    exact q.mul a.val b.val
  invert {X Y} s hs := by
    obtain ⟨e,ee⟩ := r.invert hs
    apply (Table.originalHZero_isIso_iff31 T (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) s)).mpr
    let b := (oldLiftHZeroClass85 W Y X).symm ⟨e.inv,by simpa only [neg_zero] using e.cog⟩
    have hb : (oldLiftHZeroClass85 W Y X b).val = e.inv :=
      congrArg Subtype.val ((oldLiftHZeroClass85 W Y X).apply_symm_apply _)
    refine ⟨b,?_,?_⟩
    · apply (oldLiftHZeroClass85 W X X).injective
      apply Subtype.ext
      rw [oldLiftHZeroClass_comp85,oldLiftHZeroQuotientRead_val85,hb,
        oldLiftHZeroClass_unit85,← ee]
      exact e.left
    · apply (oldLiftHZeroClass85 W Y Y).injective
      apply Subtype.ext
      rw [oldLiftHZeroClass_comp85,oldLiftHZeroQuotientRead_val85,hb,
        oldLiftHZeroClass_unit85,← ee]
      exact e.right
  represent {X Y} a := by
    let x := oldLiftHZeroClass85 W X Y a
    obtain ⟨Z,s,b,hs,hb,eq⟩ := r.represent x.property
    have hsg : s ∈ C.W Z X 0 := by
      obtain ⟨_,_,_,tri,_⟩ := hs
      exact tri.ga
    refine ⟨Z,⟨s,hsg⟩,⟨b,hb⟩,hs,?_⟩
    apply (oldLiftHZeroClass85 W Z Y).injective
    apply Subtype.ext
    change (oldLiftHZeroClass85 W Z Y ((T).comp (zero_add (0:ℤ)) a
      (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) ⟨s,hsg⟩))).val =
      (oldLiftHZeroClass85 W Z Y (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) ⟨b,hb⟩)).val
    rw [oldLiftHZeroClass_comp85,oldLiftHZeroQuotientRead_val85,oldLiftHZeroQuotientRead_val85]
    exact eq

omit [Enriched k C] in
theorem oldLiftHZeroQuotientChart_common85
    (r : RoofCalculus q C.Intrinsic) (c : CommonRefinement q C.Intrinsic) :
    (oldLiftHZeroQuotientChart85 (W:=W) r).CommonRefinement85 := by
  intro X Y Z T₀ s t a b x hs ht h₁ h₂
  let y := oldLiftHZeroClass85 W X Y x
  have e₁ := congrArg (fun z => (oldLiftHZeroClass85 W Z Y z).val) h₁
  have e₂ := congrArg (fun z => (oldLiftHZeroClass85 W T₀ Y z).val) h₂
  change (oldLiftHZeroClass85 W Z Y ((T).comp (zero_add (0:ℤ)) x
    (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) s))).val =
    (oldLiftHZeroClass85 W Z Y (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) a)).val at e₁
  change (oldLiftHZeroClass85 W T₀ Y ((T).comp (zero_add (0:ℤ)) x
    (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) t))).val =
    (oldLiftHZeroClass85 W T₀ Y (oldLiftHZeroQuotientRead85 (W:=W) (q:=q) b)).val at e₂
  rw [oldLiftHZeroClass_comp85,oldLiftHZeroQuotientRead_val85,oldLiftHZeroQuotientRead_val85] at e₁ e₂
  obtain ⟨I,f,g,hf,hg,hd,hd',hn⟩ := c hs ht a.property b.property y.property e₁ e₂
  exact ⟨I,⟨f,hf⟩,⟨g,hg⟩,hd,hd',hn⟩

#print axioms oldLiftHZeroClass_comp85
#print axioms oldLiftHZeroQuotientChart85
#print axioms oldLiftHZeroQuotientChart_common85
end HigherReconstruction.Periodic.Cat.DG
end
