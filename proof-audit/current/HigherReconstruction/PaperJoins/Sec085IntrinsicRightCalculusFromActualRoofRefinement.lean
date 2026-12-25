import HigherReconstruction.HHPeriodFractions
import HigherReconstruction.HHPeriodFunctor
import HigherReconstruction.HHPeriodIntrinsic

/-! Actual old quotient roof/refinement already force the ordinary
denominator reflection, Ore and cancellation equations. No second
Verdier calculus and no independent kernel reflection is assumed. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000
variable {O : Type v} {C V : Cat.{u} O} {q : Functor C V id}

theorem actualIntrinsicFromZeroDenominator85 {U X : O} {s : C.Hom U X}
    (h : C.Den C.Intrinsic s) (hs : s = 0) : C.Intrinsic X := by
  obtain ⟨T,b,c,t,hT⟩ := h
  have z : C.mul s (C.one X) = 0 := by rw [C.mul_one,hs]
  obtain ⟨g,hg⟩ := (t.ctr₃ X 0 ⟨C.one X,C.one_mem X⟩).mp (Subtype.ext z)
  have e := congrArg Subtype.val hg
  change C.mul b g.val = C.one X at e
  exact C.intrinsic_thick.split t.gb (by simpa only [neg_zero] using g.property) e hT

theorem actualChosenQuotientReflectsIntrinsic85
    (refineQ : CommonRefinement q C.Intrinsic) (cones : C.Cones) {X : O}
    (h : V.IsZero X) : C.Intrinsic X := by
  have hq : q.map (C.one X) = 0 := (q.one X).trans h
  obtain ⟨T,s,hs,e⟩ := refineQ.kill cones (C.one_mem X) hq
  rw [C.mul_one] at e
  exact actualIntrinsicFromZeroDenominator85 hs e

theorem actualChosenQuotientDenIffInvert85
    (r : RoofCalculus q C.Intrinsic) (refineQ : CommonRefinement q C.Intrinsic)
    (cones : C.Cones) {X Y : O} {a : C.Hom X Y}
    (ha : a ∈ C.W X Y 0) :
    C.Den C.Intrinsic a ↔ ∃ e : V.Iso X Y 0, e.hom = q.map a := by
  refine ⟨r.invert,?_⟩
  rintro ⟨e,he⟩
  obtain ⟨Z,b,c,t⟩ := cones a ha
  exact ⟨Z,b,c,t,actualChosenQuotientReflectsIntrinsic85 refineQ cones ((q.tri t).cone_zero e he)⟩

theorem actualChosenQuotientDenComp85
    (r : RoofCalculus q C.Intrinsic) (refineQ : CommonRefinement q C.Intrinsic)
    (cones : C.Cones) {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z}
    (ha : C.Den C.Intrinsic a) (hb : C.Den C.Intrinsic b) :
    C.Den C.Intrinsic (C.mul a b) := by
  have ga : a ∈ C.W X Y 0 := by
    obtain ⟨_,_,_,t,_⟩ := ha
    exact t.ga
  have gb : b ∈ C.W Y Z 0 := by
    obtain ⟨_,_,_,t,_⟩ := hb
    exact t.ga
  obtain ⟨e,he⟩ := r.invert ha
  obtain ⟨f,hf⟩ := r.invert hb
  refine (actualChosenQuotientDenIffInvert85 r refineQ cones
    (C.mul_mem' ga gb (zero_add (0:ℤ)))).mpr ⟨e.comp f (zero_add (0:ℤ)),?_⟩
  change V.mul e.hom f.hom = q.map (C.mul a b)
  rw [he,hf,q.mul]

/-- Exact source-side Ore square from the same q and common refinement. -/
theorem actualChosenQuotientSourceOre85
    (r : RoofCalculus q C.Intrinsic) (refineQ : CommonRefinement q C.Intrinsic)
    (cones : C.Cones) {X Y Z : O}
    {f : C.Hom X Z} (hf : f ∈ C.W X Z 0)
    {s : C.Hom Y Z} (hs : C.Den C.Intrinsic s) :
    ∃ (T : O) (t : C.Hom T X) (a : C.Hom T Y),
      C.Den C.Intrinsic t ∧ a ∈ C.W T Y 0 ∧ C.mul t f = C.mul a s := by
  obtain ⟨e,he⟩ := r.invert hs
  let u := V.mul (q.map f) e.inv
  have hu : u ∈ V.W X Y 0 := V.mul_mem' (q.grade hf) e.cog (by omega)
  obtain ⟨T,t,a,ht,ha,eq⟩ := r.represent hu
  have ht0 : t ∈ C.W T X 0 := by
    obtain ⟨_,_,_,tr,_⟩ := ht
    exact tr.ga
  have hs0 : s ∈ C.W Y Z 0 := by
    obtain ⟨_,_,_,tr,_⟩ := hs
    exact tr.ga
  have hq : q.map (C.mul t f) = q.map (C.mul a s) := by
    rw [q.mul,q.mul,← eq]
    change V.mul (q.map t) (q.map f) =
      V.mul (V.mul (q.map t) (V.mul (q.map f) e.inv)) (q.map s)
    rw [← he,V.assoc,V.assoc,e.right]
    exact (congrArg (V.mul (q.map t)) (V.mul_one (q.map f))).symm
  let diff := C.mul t f - C.mul a s
  have hdiff : diff ∈ C.W T Z 0 := (C.W T Z 0).sub_mem
    (C.mul_mem' ht0 hf (zero_add (0:ℤ))) (C.mul_mem' ha hs0 (zero_add (0:ℤ)))
  have hz : q.map diff = 0 := by
    dsimp only [diff]
    rw [map_sub,hq,sub_self]
  obtain ⟨U,v,hv,ev⟩ := refineQ.kill cones hdiff hz
  have hv0 : v ∈ C.W U T 0 := by
    obtain ⟨_,_,_,tr,_⟩ := hv
    exact tr.ga
  have eq' : C.mul v (C.mul t f) = C.mul v (C.mul a s) := by
    let x : C.W T Z 0 := ⟨C.mul t f,C.mul_mem' ht0 hf (zero_add (0:ℤ))⟩
    let y : C.W T Z 0 := ⟨C.mul a s,C.mul_mem' ha hs0 (zero_add (0:ℤ))⟩
    have hzero : C.pre hv0 Z 0 0 (zero_add (0:ℤ)) (x-y) = 0 := Subtype.ext ev
    rw [map_sub,sub_eq_zero] at hzero
    exact congrArg Subtype.val hzero
  exact ⟨U,C.mul v t,C.mul v a,actualChosenQuotientDenComp85 r refineQ cones hv ht,
    C.mul_mem' hv0 ha (zero_add (0:ℤ)),by rw [C.assoc,C.assoc,eq']⟩

/-- Exact source-side cancellation of a quotient equality, with an
actual source denominator, derived by common refinement. -/
theorem actualChosenQuotientSourceCancel85
    (r : RoofCalculus q C.Intrinsic) (refineQ : CommonRefinement q C.Intrinsic)
    (cones : C.Cones) {X Y Z : O}
    {f g : C.Hom X Y} (hf : f ∈ C.W X Y 0) (hg : g ∈ C.W X Y 0)
    {s : C.Hom Y Z} (hs : C.Den C.Intrinsic s) (he : C.mul f s = C.mul g s) :
    ∃ (T : O) (t : C.Hom T X), C.Den C.Intrinsic t ∧ C.mul t f = C.mul t g := by
  obtain ⟨e,ee⟩ := r.invert hs
  have h : q.map (C.mul f s) = q.map (C.mul g s) :=
    congrArg (fun x : C.Hom X Z => q.map x) he
  rw [q.mul,q.mul,← ee] at h
  have hq : q.map f = q.map g := by
    calc
      q.map f = V.mul (q.map f) (V.one Y) := (V.mul_one (q.map f)).symm
      _ = V.mul (q.map f) (V.mul e.hom e.inv) := congrArg (V.mul (q.map f)) e.left.symm
      _ = V.mul (V.mul (q.map f) e.hom) e.inv := (V.assoc (q.map f) e.hom e.inv).symm
      _ = V.mul (V.mul (q.map g) e.hom) e.inv := congrArg (fun z => V.mul z e.inv) h
      _ = V.mul (q.map g) (V.mul e.hom e.inv) := V.assoc (q.map g) e.hom e.inv
      _ = V.mul (q.map g) (V.one Y) := congrArg (V.mul (q.map g)) e.left
      _ = q.map g := V.mul_one (q.map g)
  have hdiff := (C.W X Y 0).sub_mem hf hg
  have hz : q.map (f-g) = 0 := by rw [map_sub,hq,sub_self]
  obtain ⟨T,t,ht,et⟩ := refineQ.kill cones hdiff hz
  have ht0 : t ∈ C.W T X 0 := by
    obtain ⟨_,_,_,tr,_⟩ := ht
    exact tr.ga
  let x : C.W X Y 0 := ⟨f,hf⟩
  let y : C.W X Y 0 := ⟨g,hg⟩
  have hzero : C.pre ht0 Y 0 0 (zero_add (0:ℤ)) (x-y) = 0 := Subtype.ext et
  rw [map_sub,sub_eq_zero] at hzero
  exact ⟨T,t,ht,congrArg Subtype.val hzero⟩

#print axioms actualIntrinsicFromZeroDenominator85
#print axioms actualChosenQuotientReflectsIntrinsic85
#print axioms actualChosenQuotientDenIffInvert85
#print axioms actualChosenQuotientDenComp85
#print axioms actualChosenQuotientSourceOre85
#print axioms actualChosenQuotientSourceCancel85
end HigherReconstruction.Periodic.Cat
end
