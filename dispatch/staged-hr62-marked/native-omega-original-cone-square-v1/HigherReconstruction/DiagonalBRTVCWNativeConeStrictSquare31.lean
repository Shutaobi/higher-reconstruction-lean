import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightInputs31

/-! A strict commutative square of literal native bounded arrows
induces the actual componentwise map between their original cones.
Both exact projections and inclusions agree with the original slots. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain Cochain)
open BoundedCoh (Homogeneous delta shiftOne31 shiftOneMap31)
open BoundedCoh.NativeCone31 (cone)
universe u
variable {R : Type u} [CommRing R] {A B A' B' : BoundedCoh R}

private theorem strictNativeChain_ext31 {X Y : Cochain R} {f g : Chain X Y}
    (h : f.app = g.app) : f = g := by
  cases f with
  | mk F Ft =>
    cases g with
    | mk G Gt =>
      change F = G at h
      subst G
      rfl

def strictNativeConeSquare31
    (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (g : Homogeneous A' B' 0) (hg : delta 0 g = 0)
    (u : Chain A.cochain A'.cochain) (v : Chain B.cochain B'.cochain)
    (h : Chain.comp v (coneMarkedArrowChain31 f hf) = Chain.comp (coneMarkedArrowChain31 g hg) u) :
    Chain (cone f hf).cochain (cone g hg).cochain where
  app i := ((v.app i).comp (LinearMap.fst R _ _)).prod ((u.app (i+1)).comp (LinearMap.snd R _ _))
  comm i x := by
    apply Prod.ext
    · let fa := coneMarkedArrowChain31 f hf
      let ga := coneMarkedArrowChain31 g hg
      change B'.cochain.d i (v.app i x.1) + ga.app (i+1) (u.app (i+1) x.2) =
        v.app (i+1) (B.cochain.d i x.1 + fa.app (i+1) x.2)
      have hs := congrArg (fun z : Chain A.cochain B'.cochain => z.app (i+1) x.2) h
      change v.app (i+1) (fa.app (i+1) x.2) = ga.app (i+1) (u.app (i+1) x.2) at hs
      rw [v.comm,map_add,hs]
    · change -A'.cochain.d (i+1) (u.app (i+1) x.2) = u.app (i+1+1) (-A.cochain.d (i+1) x.2)
      rw [u.comm,map_neg]

theorem strictNativeConeSquare_i31
    (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (g : Homogeneous A' B' 0) (hg : delta 0 g = 0)
    (u : Chain A.cochain A'.cochain) (v : Chain B.cochain B'.cochain)
    (h : Chain.comp v (coneMarkedArrowChain31 f hf) = Chain.comp (coneMarkedArrowChain31 g hg) u) :
    Chain.comp (strictNativeConeSquare31 f hf g hg u v h) (coneTargetInChain31 f hf) =
      Chain.comp (coneTargetInChain31 g hg) v := by
  apply strictNativeChain_ext31
  funext i
  apply LinearMap.ext
  intro x
  change (v.app i x, u.app (i+1) 0) = (v.app i x,0)
  rw [map_zero]

theorem strictNativeConeSquare_p31
    (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (g : Homogeneous A' B' 0) (hg : delta 0 g = 0)
    (u : Chain A.cochain A'.cochain) (v : Chain B.cochain B'.cochain)
    (h : Chain.comp v (coneMarkedArrowChain31 f hf) = Chain.comp (coneMarkedArrowChain31 g hg) u) :
    Chain.comp (coneSourceOutChain31 g hg) (strictNativeConeSquare31 f hf g hg u v h) =
      Chain.comp (shiftOneMap31 u) (coneSourceOutChain31 f hf) := by
  apply strictNativeChain_ext31
  funext i
  apply LinearMap.ext
  intro x
  rfl

#print axioms strictNativeConeSquare31
#print axioms strictNativeConeSquare_i31
#print axioms strictNativeConeSquare_p31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
