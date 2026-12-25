import HigherReconstruction.HHPeriodFractions
import Mathlib.CategoryTheory.Iso

/-! The quotient charts may have different Hom universes. Work in
the actual ordinary H⁰ categories, not a fake equality of the raw
dg carriers. A strict comparison commuting with the original ingress
is fully faithful on H⁰ by the two authentic roof calculi and the
target's common refinement. The proof does not require triangle
preservation by an arbitrary total-Hom regradering. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open CategoryTheory
universe u v w h w' h'
set_option autoImplicit false
variable {O : Type v} (C : Cat.{u} O)
variable {D : Type w} [Category.{h} D] (obj : O → D)

def zeroCompOf85 {X Y Z : O}
    (a : C.W X Y 0) (b : C.W Y Z 0) : C.W X Z 0 :=
  ⟨C.mul a.val b.val,C.mul_mem' a.property b.property (by decide)⟩

/-- Only degree-zero roofs, on the actual chosen ordinary source.
The denominators are exactly cones in the intrinsic subcategory. -/
structure OriginalHZeroRoofChart85 where
  read : ∀ {X Y : O}, C.W X Y 0 → (obj X ⟶ obj Y)
  comp : ∀ {X Y Z : O} (a : C.W X Y 0) (b : C.W Y Z 0),
    read (zeroCompOf85 C a b) = read a ≫ read b
  invert : ∀ {X Y : O} (s : C.W X Y 0), C.Den C.Intrinsic s.val → IsIso (read s)
  represent : ∀ {X Y : O} (a : obj X ⟶ obj Y),
    ∃ (Z : O) (s : C.W Z X 0) (b : C.W Z Y 0),
      C.Den C.Intrinsic s.val ∧ read s ≫ a = read b

namespace OriginalHZeroRoofChart85
variable {C obj}
def CommonRefinement85 (q : OriginalHZeroRoofChart85 C obj) : Prop :=
  ∀ {X Y Z T : O} {s : C.W Z X 0} {t : C.W T X 0}
    {a : C.W Z Y 0} {b : C.W T Y 0} {x : obj X ⟶ obj Y},
    C.Den C.Intrinsic s.val → C.Den C.Intrinsic t.val →
      q.read s ≫ x = q.read a → q.read t ≫ x = q.read b →
    ∃ (I : O) (f : C.W I Z 0) (g : C.W I T 0),
      C.Den C.Intrinsic (C.mul f.val s.val) ∧
      C.mul f.val s.val = C.mul g.val t.val ∧
      C.mul f.val a.val = C.mul g.val b.val

variable (q : OriginalHZeroRoofChart85 C obj)
variable {D' : Type w'} [Category.{h'} D'] (J : D ⥤ D')
variable (r : OriginalHZeroRoofChart85 C (fun X => J.obj (obj X)))
variable (comm : ∀ {X Y : O} (a : C.W X Y 0), J.map (q.read a) = r.read a)

include comm in
theorem exactIngressMap_bijective85
    (refineR : r.CommonRefinement85) (X Y : O) :
    Function.Bijective (J.map (X:=obj X) (Y:=obj Y)) := by
  constructor
  · intro a b h
    obtain ⟨Z,s,p,hs,hp⟩ := q.represent a
    obtain ⟨T,t,l,ht,hl⟩ := q.represent b
    have hp' : r.read s ≫ J.map a = r.read p := by
      calc
        _ = J.map (q.read s ≫ a) := by rw [J.map_comp,comm s]
        _ = _ := (congrArg J.map hp).trans (comm p)
    have hl' : r.read t ≫ J.map a = r.read l := by
      calc
        _ = r.read t ≫ J.map b := congrArg (fun z => r.read t ≫ z) h
        _ = J.map (q.read t ≫ b) := by rw [J.map_comp,comm t]
        _ = _ := (congrArg J.map hl).trans (comm l)
    obtain ⟨I,f,g,den,sd,pd⟩ := refineR hs ht hp' hl'
    let m := zeroCompOf85 C f s
    let n := zeroCompOf85 C g t
    have emn : m=n := Subtype.ext sd
    have epl : zeroCompOf85 C f p=zeroCompOf85 C g l := Subtype.ext pd
    letI : IsIso (q.read m) := q.invert m den
    apply (cancel_epi (q.read m)).mp
    calc
      q.read m ≫ a = q.read f ≫ (q.read s ≫ a) := by
        rw [show m=zeroCompOf85 C f s from rfl,q.comp,Category.assoc]
      _ = q.read f ≫ q.read p := congrArg (fun z => q.read f ≫ z) hp
      _ = q.read (zeroCompOf85 C f p) := (q.comp f p).symm
      _ = q.read (zeroCompOf85 C g l) := congrArg q.read epl
      _ = q.read g ≫ q.read l := q.comp g l
      _ = q.read g ≫ (q.read t ≫ b) := congrArg (fun z => q.read g ≫ z) hl.symm
      _ = q.read n ≫ b := by rw [show n=zeroCompOf85 C g t from rfl,q.comp,Category.assoc]
      _ = q.read m ≫ b := congrArg (fun z => q.read z ≫ b) emn.symm
  · intro x
    obtain ⟨Z,s,p,hs,hp⟩ := r.represent x
    letI : IsIso (q.read s) := q.invert s hs
    let a := inv (q.read s) ≫ q.read p
    refine ⟨a,?_⟩
    apply (cancel_epi (J.map (q.read s))).mp
    calc
      _ = J.map (q.read s ≫ a) := (J.map_comp _ _).symm
      _ = J.map (q.read p) := congrArg J.map (by dsimp [a]; simp)
      _ = r.read p := comm p
      _ = r.read s ≫ x := hp.symm
      _ = _ := congrArg (fun z => z ≫ x) (comm s).symm

#print axioms exactIngressMap_bijective85
end OriginalHZeroRoofChart85
end HigherReconstruction.Periodic.Cat
end
