import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreLocal31
import HigherReconstruction.DiagonalBRTVCWNativePerfectFullEpsilon31
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! An exact reduction of the CW73 interface to invariance under the
actual native quasi-isomorphisms. The original fixed-Ω precomposition
maps define the functor. The only remaining input is that those very
maps are quasi-isomorphisms; no comparison with a replacement complex
is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPreStage

open CategoryTheory BoundedCoh
open DiagonalTower (Chain Quasi)
open DiagonalClasses (H cls exacts onH onH_cls onH_bij)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C T : BoundedCoh R}

private theorem ordinaryStagePre_id31 (t : ℕ) (q : ℤ) (x : Carrier k A T t q) :
    pre k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain) q t x = x := by
  funext p i
  change (x p i).comp (atStage k (M:=A.term i) (N:=A.term i) p LinearMap.id) = x p i
  rw [atStage_id k (M:=A.term i) p,LinearMap.comp_id]

private theorem ordinaryStagePre_comp31 (f : Chain A.cochain B.cochain)
    (g : Chain B.cochain C.cochain) (t : ℕ) (q : ℤ) (x : Carrier k C T t q) :
    pre k (A:=A) (B:=B) (C:=T) f q t (pre k (A:=B) (B:=C) (C:=T) g q t x) =
      pre k (A:=A) (B:=C) (C:=T) (Chain.comp g f) q t x := by
  funext p i
  change ((x p i).comp (atStage k (M:=B.term i) (N:=C.term i) p (g.app i))).comp
      (atStage k (M:=A.term i) (N:=B.term i) p (f.app i)) =
    (x p i).comp (atStage k (M:=A.term i) (N:=C.term i) p ((g.app i).comp (f.app i)))
  rw [LinearMap.comp_assoc]
  exact congrArg (fun u => (x p i).comp u)
    (atStage_comp k (M:=A.term i) (N:=B.term i) (T:=C.term i) p (f.app i) (g.app i)).symm

def nativeCWStageH31 (T : BoundedCoh R) (t : ℕ) (q : ℤ) :
    BoundedCoh R ⥤ (ModuleCat.{u} k)ᵒᵖ where
  obj A := Opposite.op (ModuleCat.of k (H (stageComplex k A T t) q))
  map {A B} f := (ModuleCat.ofHom (onH (preChain k
    (A:=A) (B:=B) (C:=T) (show Chain A.cochain B.cochain from f) t) q)).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := (exacts (stageComplex k A T t) q).mkQ_surjective x
    change onH (preChain k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain) t) q
      (cls (stageComplex k A T t) q a) = cls (stageComplex k A T t) q a
    rw [onH_cls]
    exact congrArg (cls (stageComplex k A T t) q)
      (Subtype.ext (ordinaryStagePre_id31 k t q a.val))
  map_comp {A B C} f g := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := (exacts (stageComplex k C T t) q).mkQ_surjective x
    change onH (preChain k (A:=A) (B:=C) (C:=T) (Chain.comp g f) t) q
       (cls (stageComplex k C T t) q a) =
      onH (preChain k (A:=A) (B:=B) (C:=T) f t) q
        (onH (preChain k (A:=B) (B:=C) (C:=T) g t) q (cls (stageComplex k C T t) q a))
    simp only [onH_cls]
    exact congrArg (cls (stageComplex k A T t) q)
      (Subtype.ext (ordinaryStagePre_comp31 k f g t q a.val).symm)

def ActualCWStagePreQuasi31 : Prop :=
  ∀ (A B T : BoundedCoh R) (f : A ⟶ B) (t : ℕ), (quasiIso R) f →
    Quasi (preChain k (A:=A) (B:=B) (C:=T) f t)

theorem nativeCWStageH_inverts31 (h : ActualCWStagePreQuasi31 (R:=R) k)
    (T : BoundedCoh R) (t : ℕ) (q : ℤ) :
    (quasiIso R).IsInvertedBy (nativeCWStageH31 k T t q) := by
  intro A B f hf
  let l := onH (preChain k (A:=A) (B:=B) (C:=T) f t) q
  let e := LinearEquiv.ofBijective l (onH_bij _ (h A B T f t hf) q)
  change IsIso (e.toModuleIso.op).hom
  exact (e.toModuleIso.op).isIso_hom

theorem CW73_of_actual_stage_pre_quasi31 (h : ActualCWStagePreQuasi31 (R:=R) k) :
    CW73FirstDerivedHomInvariant31 k R := by
  rintro A B ⟨e⟩ T t q
  let G := nativeCWStageH31 k T t q
  let L := qAcLift G (nativeCWStageH_inverts31 k h T t q)
  have hG : qAc R ⋙ L = G := qAc_lift_fac G (nativeCWStageH_inverts31 k h T t q)
  have hA : L.obj ((qAc R).obj A) = G.obj A := congrArg (fun F => F.obj A) hG
  have hB : L.obj ((qAc R).obj B) = G.obj B := congrArg (fun F => F.obj B) hG
  let i : G.obj A ≅ G.obj B := (eqToIso hA).symm ≪≫ L.mapIso e ≪≫ eqToIso hB
  exact ⟨i.unop.symm.toLinearEquiv⟩

#print axioms nativeCWStageH31
#print axioms nativeCWStageH_inverts31
#print axioms CW73_of_actual_stage_pre_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPreStage
end
