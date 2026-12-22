import HigherReconstruction.DiagonalBRTVCWNativeConeStrictSquare31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! A strictly commuting native square whose vertical maps are native
isomorphisms yields the actual cone isomorphism, component by component.
This transports the genuine native-perfect condition along the
literal Fold change of coordinates, not any unrelated equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open CategoryTheory
open DiagonalTower (Chain Cochain)
open BoundedCoh (Homogeneous delta nativePerfectK31 qAc nativePerfectK31_iff_of_derivedIso)
open BoundedCoh.NativeCone31 (cone)
universe u
variable {R : Type u} [CommRing R] {A B A' B' : BoundedCoh R}

private theorem strictNativeConeIso_ext31 {X Y : Cochain R} {f g : Chain X Y}
    (h : f.app = g.app) : f = g := by
  cases f with
  | mk F hF =>
    cases g with
    | mk G hG =>
      change F = G at h
      subst G
      rfl

variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)
variable (g : Homogeneous A' B' 0) (hg : delta 0 g = 0)
variable (u : A ≅ A') (v : B ≅ B')
variable (h : (coneMarkedArrowChain31 f hf : A ⟶ B) ≫ v.hom =
  u.hom ≫ (coneMarkedArrowChain31 g hg : A' ⟶ B'))

private theorem strictNativeConeInverseSquare31 :
    (coneMarkedArrowChain31 g hg : A' ⟶ B') ≫ v.inv =
      u.inv ≫ (coneMarkedArrowChain31 f hf : A ⟶ B) := by
  have ht := congrArg (fun a : A ⟶ B' => u.inv ≫ a ≫ v.inv) h
  simpa [Category.assoc] using ht.symm

def strictNativeConeIso31 : cone f hf ≅ cone g hg where
  hom := strictNativeConeSquare31 f hf g hg u.hom v.hom h
  inv := strictNativeConeSquare31 g hg f hf u.inv v.inv (strictNativeConeInverseSquare31 f hf g hg u v h)
  hom_inv_id := by
    apply strictNativeConeIso_ext31
    funext i
    apply LinearMap.ext
    intro x
    change (v.inv.app i (v.hom.app i x.1),u.inv.app (i+1) (u.hom.app (i+1) x.2)) = x
    exact Prod.ext (congrArg (fun a : B ⟶ B => a.app i x.1) v.hom_inv_id)
      (congrArg (fun a : A ⟶ A => a.app (i+1) x.2) u.hom_inv_id)
  inv_hom_id := by
    apply strictNativeConeIso_ext31
    funext i
    apply LinearMap.ext
    intro x
    change (v.hom.app i (v.inv.app i x.1),u.hom.app (i+1) (u.inv.app (i+1) x.2)) = x
    exact Prod.ext (congrArg (fun a : B' ⟶ B' => a.app i x.1) v.inv_hom_id)
      (congrArg (fun a : A' ⟶ A' => a.app (i+1) x.2) u.inv_hom_id)

theorem strictNativeConeIso_perfect31 :
    nativePerfectK31 R (cone f hf) ↔ nativePerfectK31 R (cone g hg) :=
  nativePerfectK31_iff_of_derivedIso ((qAc R).mapIso (strictNativeConeIso31 f hf g hg u v h))

#print axioms strictNativeConeIso31
#print axioms strictNativeConeIso_perfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
