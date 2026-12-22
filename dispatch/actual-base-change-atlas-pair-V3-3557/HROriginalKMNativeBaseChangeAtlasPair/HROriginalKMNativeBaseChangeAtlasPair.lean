import HROriginalKMNativePullbackRange
import Mathlib.AlgebraicGeometry.Cover.Open

/-! Pair data for gluing a genuine scheme base change without assuming
an uninstalled arbitrary Scheme pullback API. The only input is a tested
cartesian square on each member of the exact old open cover. The two
pair legs are actual lifts over both the old scheme and the new base. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u v
variable {X S A : Scheme.{u}}

structure ChartData (C : Scheme.OpenCover.{v} X) (p : X ⟶ S) (q : A ⟶ S) where
  chart : C.I₀ → Scheme.{u}
  old : ∀ a, chart a ⟶ C.X a
  scalar : ∀ a, chart a ⟶ A
  localCartesian : ∀ a, IsPullback (old a) (scalar a) (C.f a ≫ p) q

variable {C : Scheme.OpenCover.{v} X} {p : X ⟶ S} {q : A ⟶ S} (D : ChartData C p q)

abbrev oldPair (a b : C.I₀) : Scheme.{u} := pullback (C.f a) (C.f b)

abbrev oldPairLeft (a b : C.I₀) : oldPair (C := C) a b ⟶ C.X a :=
  pullback.fst (C.f a) (C.f b)

abbrev oldPairRight (a b : C.I₀) : oldPair (C := C) a b ⟶ C.X b :=
  pullback.snd (C.f a) (C.f b)

abbrev newPair (a b : C.I₀) : Scheme.{u} :=
  pullback (D.old a) (oldPairLeft (C := C) a b)

abbrev newPairLeft (a b : C.I₀) : newPair D a b ⟶ D.chart a :=
  pullback.fst (D.old a) (oldPairLeft (C := C) a b)

abbrev newPairToOld (a b : C.I₀) : newPair D a b ⟶ oldPair (C := C) a b :=
  pullback.snd (D.old a) (oldPairLeft (C := C) a b)

theorem newPairLeft_cartesian (a b : C.I₀) :
    IsPullback (newPairLeft D a b) (newPairToOld D a b) (D.old a) (oldPairLeft (C := C) a b) :=
  IsPullback.of_hasPullback _ _

instance newPairLeft_open (a b : C.I₀) : IsOpenImmersion (newPairLeft D a b) := inferInstance

def chartIntoOld (a : C.I₀) : D.chart a ⟶ X := D.old a ≫ C.f a

theorem newPair_left_scalar (a b : C.I₀) :
    (newPairToOld D a b ≫ oldPairRight (C := C) a b) ≫ (C.f b ≫ p) =
      (newPairLeft D a b ≫ D.scalar a) ≫ q := by
  have h₁ := (newPairLeft_cartesian D a b).w
  have h₂ := (D.localCartesian a).w
  calc
    _ = (newPairToOld D a b ≫ oldPairLeft (C := C) a b) ≫ (C.f a ≫ p) := by
      have ho : oldPairRight (C := C) a b ≫ C.f b = oldPairLeft (C := C) a b ≫ C.f a :=
        (pullback.condition (f := C.f a) (g := C.f b)).symm
      simpa only [Category.assoc] using
        congrArg (fun z => newPairToOld D a b ≫ z ≫ p) ho
    _ = (newPairLeft D a b ≫ D.old a) ≫ (C.f a ≫ p) := by rw [h₁]
    _ = _ := by rw [Category.assoc, h₂, Category.assoc]

def newPairRight (a b : C.I₀) : newPair D a b ⟶ D.chart b :=
  (D.localCartesian b).lift (newPairToOld D a b ≫ oldPairRight (C := C) a b)
    (newPairLeft D a b ≫ D.scalar a) (newPair_left_scalar D a b)

theorem newPairRight_old (a b : C.I₀) :
    newPairRight D a b ≫ D.old b = newPairToOld D a b ≫ oldPairRight (C := C) a b :=
  (D.localCartesian b).lift_fst _ _ _

theorem newPairRight_scalar (a b : C.I₀) :
    newPairRight D a b ≫ D.scalar b = newPairLeft D a b ≫ D.scalar a :=
  (D.localCartesian b).lift_snd _ _ _

theorem newPair_agrees_in_old (a b : C.I₀) :
    newPairLeft D a b ≫ chartIntoOld D a = newPairRight D a b ≫ chartIntoOld D b := by
  rw [chartIntoOld, chartIntoOld, ← Category.assoc, ← Category.assoc,
    (newPairLeft_cartesian D a b).w, newPairRight_old, Category.assoc, Category.assoc, pullback.condition]

theorem newPairRight_cartesian (a b : C.I₀) :
    IsPullback (newPairRight D a b) (newPairToOld D a b) (D.old b) (oldPairRight (C := C) a b) := by
  have h := ((newPairLeft_cartesian D a b).paste_horiz (D.localCartesian a).flip).flip
  have he : oldPairLeft (C := C) a b ≫ (C.f a ≫ p) =
      oldPairRight (C := C) a b ≫ (C.f b ≫ p) := by
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  rw [he, ← newPairRight_scalar D a b] at h
  exact (IsPullback.of_bot h (newPairRight_old D a b).symm (D.localCartesian b)).flip

instance newPairRight_open (a b : C.I₀) : IsOpenImmersion (newPairRight D a b) := by
  let P := newPairRight_cartesian D a b
  let e := P.isoPullback
  have h : e.hom ≫ pullback.fst (D.old b) (oldPairRight (C := C) a b) = newPairRight D a b :=
    P.isoPullback_hom_fst
  rw [← h]
  letI : IsIso e.hom := inferInstance
  infer_instance

theorem newPair_hom_ext (a b : C.I₀) {W : Scheme.{u}} {f g : W ⟶ newPair D a b}
    (h₁ : f ≫ newPairLeft D a b = g ≫ newPairLeft D a b)
    (h₂ : f ≫ newPairRight D a b = g ≫ newPairRight D a b) : f = g := by
  apply (newPairLeft_cartesian D a b).hom_ext h₁
  apply pullback.hom_ext
  · calc
      _ = (f ≫ newPairLeft D a b) ≫ D.old a := by
        simp only [Category.assoc, (newPairLeft_cartesian D a b).w]
      _ = (g ≫ newPairLeft D a b) ≫ D.old a := congrArg (fun z => z ≫ D.old a) h₁
      _ = _ := by simp only [Category.assoc, (newPairLeft_cartesian D a b).w]
  · calc
      _ = (f ≫ newPairRight D a b) ≫ D.old b := by simp only [Category.assoc, newPairRight_old]
      _ = (g ≫ newPairRight D a b) ≫ D.old b := congrArg (fun z => z ≫ D.old b) h₂
      _ = _ := by simp only [Category.assoc, newPairRight_old]

#print axioms newPairLeft_cartesian
#print axioms newPairRight_old
#print axioms newPairRight_scalar
#print axioms newPairRight_cartesian
#print axioms newPair_hom_ext

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
