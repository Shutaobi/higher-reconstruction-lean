import D5GeoKMW4ActualProductUniversal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
The actual affine W4 ambient chart is the product over the original old
v=1 chart of precisely the four standard affine factors. The universal
property is for arbitrary test schemes, over the original base, via Γ–Spec.
The object and projected morphisms retain their explicit ring realizations.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable (K : Type u) [Field K]

abbrev w4RelativeOldBase : Scheme.{u} := Spec (CommRingCat.of (OldVChart K))
abbrev w4RelativeAmbient : Scheme.{u} := Spec (CommRingCat.of (B4 K))
abbrev w4RelativeFactor : Scheme.{u} := Spec (CommRingCat.of (W4SingleFactor K))

def w4RelativeAmbientToOld : w4RelativeAmbient K ⟶ w4RelativeOldBase K :=
  Spec.map (CommRingCat.ofHom (w4ProductOldBase K))

def w4RelativeFactorToOld : w4RelativeFactor K ⟶ w4RelativeOldBase K :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : OldVChart K →+* W4SingleFactor K))

def w4RelativeAmbientToFactor (j : W4ProjectiveRatio) :
    w4RelativeAmbient K ⟶ w4RelativeFactor K :=
  Spec.map (CommRingCat.ofHom (w4OriginalFactor K j))

theorem w4RelativeAmbientToFactor_over_old (j : W4ProjectiveRatio) :
    w4RelativeAmbientToFactor K j ≫ w4RelativeFactorToOld K = w4RelativeAmbientToOld K := by
  unfold w4RelativeAmbientToFactor w4RelativeFactorToOld w4RelativeAmbientToOld
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : CommRingCat.of (OldVChart K) ⟶ CommRingCat.of (B4 K) => Spec.map f)
  apply congrArg (fun f : OldVChart K →+* B4 K => CommRingCat.ofHom f)
  apply RingHom.ext
  intro a
  exact w4OriginalFactor_C K j a

section SpecAdjunction
variable {T : Scheme.{u}} {A B : CommRingCat.{u}}

private def readAffineTarget (f : T ⟶ Spec A) : A →+* Γ(T, ⊤) :=
  (((ΓSpec.adjunction.homEquiv T (op A)).symm f).unop).hom

private theorem readAffineTarget_comp (f : T ⟶ Spec B) (g : A ⟶ B) :
    readAffineTarget (f ≫ Spec.map g) = (readAffineTarget f).comp g.hom := by
  change (((ΓSpec.adjunction.homEquiv T (op A)).symm
      (f ≫ Scheme.Spec.map g.op)).unop).hom = _
  simp only [ΓSpec.adjunction.homEquiv_naturality_right_symm, unop_comp, Quiver.Hom.unop_op,
    CommRingCat.hom_comp, readAffineTarget]

private theorem readAffineTarget_injective :
    Function.Injective (readAffineTarget : (T ⟶ Spec A) → (A →+* Γ(T, ⊤))) := by
  intro f g h
  apply (ΓSpec.adjunction.homEquiv T (op A)).symm.injective
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext h

private def toAffineTarget (h : A →+* Γ(T, ⊤)) : T ⟶ Spec A :=
  (ΓSpec.adjunction.homEquiv T (op A)) (CommRingCat.ofHom h).op
private theorem readAffineTarget_to (h : A →+* Γ(T, ⊤)) :
    readAffineTarget (toAffineTarget h) = h := by
  simp only [readAffineTarget, toAffineTarget, Equiv.symm_apply_apply, Quiver.Hom.unop_op,
    CommRingCat.hom_ofHom]

end SpecAdjunction

section UniversalProperty
variable {T : Scheme.{u}}
variable (a : T ⟶ w4RelativeOldBase K)
variable (g : W4ProjectiveRatio → (T ⟶ w4RelativeFactor K))
variable (hg : ∀ j, g j ≫ w4RelativeFactorToOld K = a)

private theorem w4RelativeAmbient_read_base (j : W4ProjectiveRatio) (r : OldVChart K) :
    readAffineTarget (g j) (MvPolynomial.C r) = readAffineTarget a r := by
  have h := congrArg readAffineTarget (hg j)
  change readAffineTarget (g j ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.C : OldVChart K →+* W4SingleFactor K))) = _ at h
  rw [readAffineTarget_comp, CommRingCat.hom_ofHom] at h
  exact congrArg (fun ψ : OldVChart K →+* Γ(T, ⊤) => ψ r) h

def w4RelativeAmbientLift : T ⟶ w4RelativeAmbient K :=
  toAffineTarget (w4OriginalProductLift K (readAffineTarget a) (fun j => readAffineTarget (g j)))

private theorem w4RelativeAmbientLift_read :
    readAffineTarget (w4RelativeAmbientLift K a g) =
      w4OriginalProductLift K (readAffineTarget a) (fun j => readAffineTarget (g j)) :=
  readAffineTarget_to _

theorem w4RelativeAmbientLift_over_old :
    w4RelativeAmbientLift K a g ≫ w4RelativeAmbientToOld K = a := by
  apply readAffineTarget_injective
  unfold w4RelativeAmbientToOld
  rw [readAffineTarget_comp, CommRingCat.hom_ofHom, w4RelativeAmbientLift_read]
  apply RingHom.ext
  intro r
  exact w4OriginalProductLift_C K (readAffineTarget a) (fun j => readAffineTarget (g j)) r

theorem w4RelativeAmbientLift_factor (j : W4ProjectiveRatio) :
    w4RelativeAmbientLift K a g ≫ w4RelativeAmbientToFactor K j = g j := by
  apply readAffineTarget_injective
  unfold w4RelativeAmbientToFactor
  rw [readAffineTarget_comp, CommRingCat.hom_ofHom, w4RelativeAmbientLift_read]
  exact w4OriginalProductLift_factor K (readAffineTarget a) (fun j => readAffineTarget (g j))
    (w4RelativeAmbient_read_base K a g hg) j

theorem w4RelativeAmbientLift_unique (F : T ⟶ w4RelativeAmbient K)
    (hF : ∀ j, F ≫ w4RelativeAmbientToFactor K j = g j) :
    F = w4RelativeAmbientLift K a g := by
  apply readAffineTarget_injective
  rw [w4RelativeAmbientLift_read]
  apply w4OriginalProductLift_unique K _ _ (w4RelativeAmbient_read_base K a g hg)
  intro j
  have h := congrArg readAffineTarget (hF j)
  change readAffineTarget (F ≫ Spec.map (CommRingCat.ofHom (w4OriginalFactor K j))) = _ at h
  rw [readAffineTarget_comp, CommRingCat.hom_ofHom] at h
  exact h

end UniversalProperty

/-- Precisely the relative product of the four specified affine schemes. -/
def w4ActualAffineFan : Fan (fun _ : W4ProjectiveRatio => Over.mk (w4RelativeFactorToOld K)) :=
  Fan.mk (Over.mk (w4RelativeAmbientToOld K))
    (fun j => Over.homMk (w4RelativeAmbientToFactor K j) (w4RelativeAmbientToFactor_over_old K j))

def w4ActualAffineFan_limit : IsLimit (w4ActualAffineFan K) :=
  mkFanLimit _ (fun s => Over.homMk
    (w4RelativeAmbientLift K s.pt.hom (fun j => (s.proj j).left))
    (w4RelativeAmbientLift_over_old K s.pt.hom (fun j => (s.proj j).left)))
    (fun s j => Over.OverMorphism.ext <|
      w4RelativeAmbientLift_factor K s.pt.hom (fun i => (s.proj i).left)
        (fun i => Over.w (s.proj i)) j)
    (fun s m hm => Over.OverMorphism.ext <|
      w4RelativeAmbientLift_unique K s.pt.hom (fun j => (s.proj j).left)
        (fun j => Over.w (s.proj j)) m.left
        (fun j => congrArg (fun f : s.pt ⟶ Over.mk (w4RelativeFactorToOld K) => f.left)
          (hm j)))

#print axioms w4RelativeAmbientToFactor_over_old
#print axioms w4RelativeAmbientLift_factor
#print axioms w4RelativeAmbientLift_unique
#print axioms w4ActualAffineFan_limit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
