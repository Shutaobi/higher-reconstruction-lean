import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31
import HigherReconstruction.PaperJoins.Sec085Keller410GenuineRelativeRegularModelLift

/-! The category here has actual small dg tables and genuine strict dg
functors as its morphisms (both object and chain maps). In this category,
a chosen trivial cofibration into a Morita-fibrant replacement permits
a strict extension, not merely an H⁰-factorization or an unrelated
choice of morphism between old worlds. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
open DiagonalTower (Chain)
universe u
set_option autoImplicit false
set_option maxRecDepth 5400

structure NativeLargeDGCat85 (k : Type u) [Field k] where
  Obj : Type (u+1)
  dg : Table.{u,u+1,u+1} k Obj

structure NativeLargeDGMap85 {k : Type u} [Field k] (A B : NativeLargeDGCat85 k) where
  obj : A.Obj → B.Obj
  strict : Table.StrictConeFunctor31 A.dg B.dg obj

variable {k : Type u} [Field k] {A B C : NativeLargeDGCat85 k}

def NativeLargeDGMap85.ident (A : NativeLargeDGCat85 k) : NativeLargeDGMap85 A A where
  obj := id
  strict := {
    map := fun X Y => Chain.id (A.dg.hom X Y)
    unit := fun _ => rfl
    comp := fun _ _ _ => rfl }

def NativeLargeDGMap85.follow (f : NativeLargeDGMap85 A B) (g : NativeLargeDGMap85 B C) :
    NativeLargeDGMap85 A C where
  obj := fun X => g.obj (f.obj X)
  strict := {
    map := fun X Y => (g.strict.map (f.obj X) (f.obj Y)).comp (f.strict.map X Y)
    unit := fun X =>
      (congrArg (fun a => (g.strict.map (f.obj X) (f.obj X)).app 0 a) (f.strict.unit X)).trans
        (g.strict.unit _)
    comp := fun {X _Y Z _i _j n} e x y =>
      (congrArg (fun a => (g.strict.map (f.obj X) (f.obj Z)).app n a) (f.strict.comp e x y)).trans
        (g.strict.comp e _ _) }

instance nativeLargeDGCatCategory85 : CategoryTheory.Category (NativeLargeDGCat85 k) where
  Hom := NativeLargeDGMap85
  id := NativeLargeDGMap85.ident
  comp := NativeLargeDGMap85.follow
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

/-- This is the actual H⁰ functor of the strict arrow, with its
unmodified object labels. -/
abbrev NativeLargeDGMap85.hZero (f : NativeLargeDGMap85 A B) :=
  TableHomLift31.strictConeFunctorHZero31 f.strict

/-- No `Hom`-coordinate dictionary and no assumed candidate for the
diagonal map: model-category RLP here produces a genuine strict map
between the two actual dg tables, fixing the full source restriction. -/
def nativeStrictKellerKarLift85
    (K : HigherReconstruction.PeifferBar.Adjoined.KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    {W Z Y : NativeLargeDGCat85 k} (j : W ⟶ Z) (hj : K.trivialCof j) (g : W ⟶ Y)
    (hf : K.MoritaFibrant Y) : {H : Z ⟶ Y // j ≫ H = g} := by
  let sq : CommSq g j (K.terminal.from Y) (K.terminal.from Z) :=
    ⟨K.terminal.hom_ext _ _⟩
  letI : HasLiftingProperty j (K.terminal.from Y) := K.lifting j hj Y hf
  exact ⟨sq.lift,sq.fac_left⟩

/-- At a genuine Karoubi inclusion, every object z is such a retract
on the induced ordinary category; the retraction need not be given by
a split strict chain idempotent. -/
def NativeKarHZeroDense85 {W Z : NativeLargeDGCat85 k} (j : W ⟶ Z) : Prop :=
  ∀ z : Z.Obj, ∃ w : W.Obj,
    ∃ i : (⟨z⟩ : Table.OriginalHZeroObj31 Z.dg) ⟶ ⟨j.obj w⟩,
    ∃ p : (⟨j.obj w⟩ : Table.OriginalHZeroObj31 Z.dg) ⟶ ⟨z⟩, i ≫ p = 𝟙 _

def NativeHZeroRetractClosed85 (Y : NativeLargeDGCat85 k) (P : Y.Obj → Prop) : Prop :=
  ∀ (x y : Y.Obj) (i : (⟨x⟩ : Table.OriginalHZeroObj31 Y.dg) ⟶ ⟨y⟩)
    (r : (⟨y⟩ : Table.OriginalHZeroObj31 Y.dg) ⟶ ⟨x⟩), i ≫ r = 𝟙 _ → P y → P x

/-- The images on the entire split completion land in P, not just the
objects already in W. The only inputs about the source and support are
degree-zero retracts and closure under them, respectively. -/
theorem actualStrictKarLiftLandsInSameRetractClosure85
    {W Z Y : NativeLargeDGCat85 k} (j : W ⟶ Z) (g : W ⟶ Y) (H : Z ⟶ Y)
    (fac : j ≫ H = g) (dense : NativeKarHZeroDense85 j)
    (P : Y.Obj → Prop) (closed : NativeHZeroRetractClosed85 Y P)
    (base : ∀ w, P (g.obj w)) : ∀ z, P (H.obj z) := by
  intro z
  obtain ⟨w,i,r,ir⟩ := dense z
  let J := NativeLargeDGMap85.hZero H
  have he : H.obj (j.obj w) = g.obj w := congrArg (fun m : W ⟶ Y => m.obj w) fac
  apply closed (H.obj z) (H.obj (j.obj w)) (J.map i) (J.map r)
  · exact (J.map_comp i r).symm.trans ((congrArg J.map ir).trans (J.map_id _))
  · exact he.symm ▸ base w

#print axioms nativeLargeDGCatCategory85
#print axioms nativeStrictKellerKarLift85
#print axioms actualStrictKarLiftLandsInSameRetractClosure85
end HigherReconstruction.PointRecovery.Morita
end