import Mathlib.AlgebraicGeometry.Gluing

/-! Local-to-global native pullback descent along an open cover of the
old scheme. Uses actual cartesian chart restrictions and actual affine
base-change squares as inputs; neither of those is manufactured. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMBaseChangeOpenDescent

universe u v
variable {X Y S A : Scheme.{u}}
variable {p : X ⟶ S} {q : A ⟶ S} {f : Y ⟶ X} {g : Y ⟶ A}

structure Data (C : Scheme.OpenCover.{v} X) (p : X ⟶ S) (q : A ⟶ S) (f : Y ⟶ X) (g : Y ⟶ A) where
  square : f ≫ p = g ≫ q
  chart : C.I₀ → Scheme.{u}
  inc : ∀ a, chart a ⟶ Y
  toOld : ∀ a, chart a ⟶ C.X a
  restricted : ∀ a, IsPullback (inc a) (toOld a) f (C.f a)
  localPB : ∀ a, IsPullback (toOld a) (inc a ≫ g) (C.f a ≫ p) q

variable {C : Scheme.OpenCover.{v} X} (P : Data C p q f g)

private theorem eq_if_chart_reads {W : Scheme.{u}} (a : C.I₀)
    (k : W ⟶ P.chart a) (l : W ⟶ Y)
    (hl : l ≫ f = k ≫ P.toOld a ≫ C.f a)
    (hr : l ≫ g = k ≫ P.inc a ≫ g) : l = k ≫ P.inc a := by
  have hw : l ≫ f = (k ≫ P.toOld a) ≫ C.f a := by simpa only [Category.assoc] using hl
  let m := (P.restricted a).lift l (k ≫ P.toOld a) hw
  have mi : m ≫ P.inc a = l := (P.restricted a).lift_fst _ _ _
  have mo : m ≫ P.toOld a = k ≫ P.toOld a := (P.restricted a).lift_snd _ _ _
  have hm : m = k := by
    apply (P.localPB a).hom_ext
    · exact mo
    · rw [← Category.assoc, mi]
      exact hr
  rw [← hm, mi]

variable (D : PullbackCone p q)

private abbrev testCover : Scheme.OpenCover.{v} D.pt := C.pullback₁ D.fst

private theorem testChart_read (a : C.I₀) :
    (testCover (C := C) D).f a ≫ D.fst = (C.pullbackHom D.fst a) ≫ C.f a :=
  (C.pullbackHom_map D.fst a).symm

private theorem testLocal_square (a : C.I₀) :
    C.pullbackHom D.fst a ≫ (C.f a ≫ p) = ((testCover (C := C) D).f a ≫ D.snd) ≫ q := by
  simp only [← Category.assoc, ← testChart_read (C := C) D a]
  simpa only [Category.assoc] using congrArg (fun k => (testCover (C := C) D).f a ≫ k) D.condition

private def testLocalLift (a : C.I₀) : (testCover (C := C) D).X a ⟶ P.chart a :=
  (P.localPB a).lift (C.pullbackHom D.fst a) ((testCover (C := C) D).f a ≫ D.snd) (testLocal_square (C := C) D a)

private theorem testLocalLift_old (a : C.I₀) :
    (testLocalLift P D a ≫ P.inc a) ≫ f = (testCover (C := C) D).f a ≫ D.fst := by
  rw [Category.assoc, (P.restricted a).w, ← Category.assoc]
  have h : testLocalLift P D a ≫ P.toOld a = C.pullbackHom D.fst a :=
    (P.localPB a).lift_fst _ _ _
  rw [h, testChart_read (C := C) D a]

private theorem testLocalLift_new (a : C.I₀) :
    (testLocalLift P D a ≫ P.inc a) ≫ g = (testCover (C := C) D).f a ≫ D.snd := by
  rw [Category.assoc]
  exact (P.localPB a).lift_snd _ _ _

private theorem testLocalGlue (a b : C.I₀) :
    pullback.fst ((testCover (C := C) D).f a) ((testCover (C := C) D).f b) ≫ (testLocalLift P D a ≫ P.inc a) =
      pullback.snd ((testCover (C := C) D).f a) ((testCover (C := C) D).f b) ≫ (testLocalLift P D b ≫ P.inc b) := by
  let l := pullback.fst ((testCover (C := C) D).f a) ((testCover (C := C) D).f b)
  let r := pullback.snd ((testCover (C := C) D).f a) ((testCover (C := C) D).f b)
  let u := testLocalLift P D a
  let z := r ≫ testLocalLift P D b ≫ P.inc b
  have h : l ≫ (testCover (C := C) D).f a = r ≫ (testCover (C := C) D).f b := pullback.condition
  have ho : z ≫ f = (l ≫ u) ≫ P.toOld a ≫ C.f a := by
    change (r ≫ (testLocalLift P D b ≫ P.inc b)) ≫ f = _
    rw [Category.assoc, testLocalLift_old, ← Category.assoc, ← h, Category.assoc, testChart_read (C := C) D a]
    have hu : u ≫ P.toOld a = C.pullbackHom D.fst a := (P.localPB a).lift_fst _ _ _
    rw [Category.assoc, ← Category.assoc u, hu]
  have hn : z ≫ g = (l ≫ u) ≫ P.inc a ≫ g := by
    change (r ≫ (testLocalLift P D b ≫ P.inc b)) ≫ g = (l ≫ u) ≫ P.inc a ≫ g
    rw [Category.assoc, testLocalLift_new, ← Category.assoc, ← h, Category.assoc,
      Category.assoc, ← Category.assoc u, testLocalLift_new]
  simpa only [l, r, u, z, Category.assoc] using (eq_if_chart_reads P a (l ≫ u) z ho hn).symm

def baseChangeLift : D.pt ⟶ Y :=
  (testCover (C := C) D).glueMorphisms (fun a => testLocalLift P D a ≫ P.inc a) (testLocalGlue P D)

private theorem baseChangeLift_on_chart (a : C.I₀) :
    (testCover (C := C) D).f a ≫ baseChangeLift P D = testLocalLift P D a ≫ P.inc a :=
  (testCover (C := C) D).ι_glueMorphisms
    (fun i => testLocalLift P D i ≫ P.inc i) (testLocalGlue P D) a

theorem baseChangeLift_reads_old : baseChangeLift P D ≫ f = D.fst := by
  apply (testCover (C := C) D).hom_ext
  intro a
  rw [← Category.assoc, baseChangeLift_on_chart]
  exact testLocalLift_old P D a

theorem baseChangeLift_reads_new : baseChangeLift P D ≫ g = D.snd := by
  apply (testCover (C := C) D).hom_ext
  intro a
  rw [← Category.assoc, baseChangeLift_on_chart]
  exact testLocalLift_new P D a

theorem baseChangeLift_unique (m : D.pt ⟶ Y) (hm₀ : m ≫ f = D.fst) (hm₁ : m ≫ g = D.snd) :
    m = baseChangeLift P D := by
  apply (testCover (C := C) D).hom_ext
  intro a
  rw [baseChangeLift_on_chart]
  refine eq_if_chart_reads P a (testLocalLift P D a) ((testCover (C := C) D).f a ≫ m) ?_ ?_
  · rw [Category.assoc, hm₀, testChart_read (C := C) D a]
    simpa only [Category.assoc] using congrArg (fun k => k ≫ C.f a) ((P.localPB a).lift_fst _ _ _).symm
  · rw [Category.assoc, hm₁]
    simpa only [Category.assoc] using (testLocalLift_new P D a).symm

include P in
theorem global_isPullback : IsPullback f g p q := by
  refine ⟨⟨P.square⟩, ⟨?_⟩⟩
  exact PullbackCone.IsLimit.mk P.square (baseChangeLift P) (baseChangeLift_reads_old P)
    (baseChangeLift_reads_new P) (baseChangeLift_unique P)

#print axioms baseChangeLift_reads_old
#print axioms baseChangeLift_reads_new
#print axioms baseChangeLift_unique
#print axioms global_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMBaseChangeOpenDescent
