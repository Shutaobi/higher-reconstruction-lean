import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Defs

/-! An actual bounded coherent mapping cylinder for the native first
localization. This proves the chain-to-homotopy-category part of the
source dictionary: qAc identifies genuine chain homotopies. It does
not assert a Yoneda comparison or use any singularity quotient. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.FirstCylinder
open CategoryTheory
open DiagonalTower (Cochain Chain Cover Quasi)
open BoundedCoh (qAc qAc_inverts)

universe u
variable {R : Type u} [CommRing R]

private abbrev CylTerm (A : BoundedCoh R) (i : ℤ) :=
  A.cochain.X i × (A.cochain.X i × A.cochain.X (i+1))

private def left (A : BoundedCoh R) (i : ℤ) : CylTerm A i →ₗ[R] A.cochain.X i :=
  LinearMap.fst R _ _
private def middle (A : BoundedCoh R) (i : ℤ) : CylTerm A i →ₗ[R] A.cochain.X i :=
  (LinearMap.fst R _ _).comp (LinearMap.snd R _ _)
private def right (A : BoundedCoh R) (i : ℤ) : CylTerm A i →ₗ[R] A.cochain.X (i+1) :=
  (LinearMap.snd R _ _).comp (LinearMap.snd R _ _)

/-- Finite generation of the actual product terms, using only the
existing span lemmas rather than a new global product instance. -/
private theorem finiteProd (X Y : Type u) [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (hX : Module.Finite R X) (hY : Module.Finite R Y) :
    Module.Finite R (X × Y) := by
  obtain ⟨S, hSf, hSs⟩ := Submodule.fg_def.mp hX.1
  obtain ⟨T, hTf, hTs⟩ := Submodule.fg_def.mp hY.1
  refine ⟨Submodule.fg_def.mpr
    ⟨LinearMap.inl R X Y '' S ∪ LinearMap.inr R X Y '' T,
      (hSf.image (LinearMap.inl R X Y)).union (hTf.image (LinearMap.inr R X Y)), ?_⟩⟩
  rw [LinearMap.span_inl_union_inr, hSs, hTs, Submodule.prod_top]

/-- d(x,y,z) = (dx+z,dy-z,-dz). The normalizations retain the
unshifted source terms of the actual bounded coherent complex. -/
def cylinder (A : BoundedCoh R) : BoundedCoh R where
  cochain := {
    X := CylTerm A
    d := fun i => (((A.cochain.d i).comp (left A i)) + right A i).prod
      ((((A.cochain.d i).comp (middle A i)) - right A i).prod
        (-((A.cochain.d (i+1)).comp (right A i))))
    dd := by
      intro i x
      apply Prod.ext
      · change A.cochain.d (i+1) (A.cochain.d i x.1 + x.2.2) +
          (-A.cochain.d (i+1) x.2.2) = 0
        rw [map_add, A.cochain.dd, zero_add, add_neg_cancel]
      · apply Prod.ext
        · change A.cochain.d (i+1) (A.cochain.d i x.2.1 - x.2.2) -
            (-A.cochain.d (i+1) x.2.2) = 0
          rw [map_sub, A.cochain.dd, zero_sub, sub_self]
        · change -A.cochain.d (i+1+1) (-A.cochain.d (i+1) x.2.2) = 0
          rw [map_neg, A.cochain.dd, neg_zero, neg_zero] }
  finiteTerm i := by
    change Module.Finite R (CylTerm A i)
    exact finiteProd _ _ (A.finiteTerm i)
      (finiteProd _ _ (A.finiteTerm i) (A.finiteTerm (i+1)))
  lower := A.lower - 1
  upper := A.upper
  outside := by
    intro i h
    have hi : i < A.lower ∨ A.upper < i := by omega
    have hj : i+1 < A.lower ∨ A.upper < i+1 := by omega
    letI : Subsingleton (A.cochain.X i) := A.outside i hi
    letI : Subsingleton (A.cochain.X (i+1)) := A.outside (i+1) hj
    change Subsingleton (CylTerm A i)
    infer_instance

def project (A : BoundedCoh R) : cylinder A ⟶ A :=
  (show Chain (cylinder A).cochain A.cochain from {
    app i := left A i + middle A i
    comm i x := by
      change A.cochain.d i (x.1 + x.2.1) =
        (A.cochain.d i x.1 + x.2.2) + (A.cochain.d i x.2.1 - x.2.2)
      rw [map_add]
      abel })

def includeLeft (A : BoundedCoh R) : A ⟶ cylinder A :=
  (show Chain A.cochain (cylinder A).cochain from {
    app i := (LinearMap.id : A.cochain.X i →ₗ[R] A.cochain.X i).prod 0
    comm i x := by
      change (A.cochain.d i x + 0, (A.cochain.d i 0 - 0,
          -A.cochain.d (i+1) 0)) = (A.cochain.d i x, (0, 0))
      simp only [map_zero, add_zero, sub_zero, neg_zero] })

def includeRight (A : BoundedCoh R) : A ⟶ cylinder A :=
  (show Chain A.cochain (cylinder A).cochain from {
    app i := (0 : A.cochain.X i →ₗ[R] A.cochain.X i).prod
      ((LinearMap.id : A.cochain.X i →ₗ[R] A.cochain.X i).prod 0)
    comm i x := by
      change (A.cochain.d i 0 + 0, (A.cochain.d i x - 0,
          -A.cochain.d (i+1) 0)) = (0, (A.cochain.d i x, 0))
      simp only [map_zero, add_zero, sub_zero, neg_zero] })

private theorem chain_ext {X Y : Cochain.{u,u} R} {f g : Chain X Y}
    (h : f.app = g.app) : f = g := by
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at h
      subst ga
      rfl

theorem project_left (A : BoundedCoh R) : includeLeft A ≫ project A = 𝟙 A := by
  apply chain_ext
  funext i
  exact LinearMap.ext (fun x => add_zero x)

theorem project_right (A : BoundedCoh R) : includeRight A ≫ project A = 𝟙 A := by
  apply chain_ext
  funext i
  exact LinearMap.ext (fun x => zero_add x)

theorem project_cover (A : BoundedCoh R) :
    Cover (show Chain (cylinder A).cochain A.cochain from project A) := by
  constructor
  · intro i z
    exact ⟨(z, (0, 0)), add_zero z⟩
  · intro i x hx hp
    have hx1 : A.cochain.d (i+1) x.1 + x.2.2 = 0 :=
      congrArg Prod.fst hx
    have hpx : x.1 + x.2.1 = 0 := hp
    have hy : -x.1 = x.2.1 := by
      calc
        _ = -x.1 + (x.1 + x.2.1) := by rw [hpx, add_zero]
        _ = _ := by abel
    have hz : -A.cochain.d (i+1) x.1 = x.2.2 := by
      calc
        _ = -A.cochain.d (i+1) x.1 + (A.cochain.d (i+1) x.1 + x.2.2) := by
          rw [hx1, add_zero]
        _ = _ := by abel
    refine ⟨(0, (0, x.1)), ?_, add_zero _⟩
    apply Prod.ext
    · change A.cochain.d i 0 + x.1 = x.1
      rw [map_zero, zero_add]
    · apply Prod.ext
      · change A.cochain.d i 0 - x.1 = x.2.1
        rw [map_zero, zero_sub, hy]
      · exact hz

theorem qAc_cylinder_ends (A : BoundedCoh R) :
    (qAc R).map (includeLeft A) = (qAc R).map (includeRight A) := by
  letI : IsIso ((qAc R).map (project A)) :=
    qAc_inverts (R:=R) (project A) (Cover.quasi (project_cover A))
  apply (cancel_mono ((qAc R).map (project A))).mp
  calc
    _ = (qAc R).map (includeLeft A ≫ project A) :=
      ((qAc R).map_comp _ _).symm
    _ = (qAc R).map (includeRight A ≫ project A) := by rw [project_left, project_right]
    _ = _ := (qAc R).map_comp _ _

variable {A B : BoundedCoh R}

/-- The literal extension over the cylinder, not a change of the
objects or an arbitrary representative of one endpoint. -/
def extend (f g : Chain A.cochain B.cochain)
    (H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    (hH : ∀ i z, f.app (i+1) z - g.app (i+1) z =
      B.cochain.d i (H i z) + H (i+1) (A.cochain.d (i+1) z)) :
    cylinder A ⟶ B :=
  (show Chain (cylinder A).cochain B.cochain from {
    app i := (f.app i).comp (left A i) + (g.app i).comp (middle A i) +
      (H i).comp (right A i)
    comm i x := by
      change B.cochain.d i (f.app i x.1 + g.app i x.2.1 + H i x.2.2) =
        f.app (i+1) (A.cochain.d i x.1 + x.2.2) +
          g.app (i+1) (A.cochain.d i x.2.1 - x.2.2) +
          H (i+1) (-A.cochain.d (i+1) x.2.2)
      simp only [map_add, map_sub, map_neg, f.comm, g.comm]
      have e : B.cochain.d i (H i x.2.2) =
          f.app (i+1) x.2.2 - g.app (i+1) x.2.2 -
            H (i+1) (A.cochain.d (i+1) x.2.2) := by
        calc
          _ = (B.cochain.d i (H i x.2.2) + H (i+1) (A.cochain.d (i+1) x.2.2)) -
              H (i+1) (A.cochain.d (i+1) x.2.2) := by abel
          _ = _ := by rw [← hH i x.2.2]
      rw [e]
      abel })

theorem qAc_identifies_homotopy (f g : Chain A.cochain B.cochain)
    (H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    (hH : ∀ i z, f.app (i+1) z - g.app (i+1) z =
      B.cochain.d i (H i z) + H (i+1) (A.cochain.d (i+1) z)) :
    (qAc R).map (show A ⟶ B from f) = (qAc R).map (show A ⟶ B from g) := by
  have hl : includeLeft A ≫ extend f g H hH = (show A ⟶ B from f) := by
    apply chain_ext
    funext i
    apply LinearMap.ext
    intro x
    change f.app i x + g.app i 0 + H i 0 = f.app i x
    simp only [map_zero, add_zero]
  have hr : includeRight A ≫ extend f g H hH = (show A ⟶ B from g) := by
    apply chain_ext
    funext i
    apply LinearMap.ext
    intro x
    change f.app i 0 + g.app i x + H i 0 = g.app i x
    simp only [map_zero, zero_add, add_zero]
  calc
    _ = (qAc R).map (includeLeft A) ≫ (qAc R).map (extend f g H hH) := by
      rw [← (qAc R).map_comp, hl]
    _ = (qAc R).map (includeRight A) ≫ (qAc R).map (extend f g H hH) := by
      rw [qAc_cylinder_ends]
    _ = _ := by rw [← (qAc R).map_comp, hr]

#print axioms project_cover
#print axioms qAc_cylinder_ends
#print axioms qAc_identifies_homotopy
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.FirstCylinder
end
