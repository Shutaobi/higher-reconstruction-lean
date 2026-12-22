import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31
import HigherReconstruction.DiagonalBRTVNativeChainConeShiftGrade31

/-! The right-hand Hom lift into the literal signed native cone:
the first row is the specified degree-zero rewrite of the nullhomotopy,
and the second row is the given map to A[1]. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

structure ActualNativeConeSourceFillRows31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (g : X ⟶ nativeShift31 A 1) where
  app : ∀ i : ℤ, X.cochain.X i →ₗ[R] B.cochain.X i
  signed : ∀ (i : ℤ) (x : X.cochain.X i),
    B.cochain.d i (app i x) +
      (show Chain A.cochain B.cochain from f).app (i+1)
        ((show Chain X.cochain (nativeShift31 A 1).cochain from g).app i x) =
      app (i+1) (X.cochain.d i x)

def actualNativeChainConeSourceFillMap31 {X A B : BoundedCoh R}
    {f : A ⟶ B} {g : X ⟶ nativeShift31 A 1} (H : ActualNativeConeSourceFillRows31 f g) :
    X ⟶ chainCone31 f := by
  let G : Chain X.cochain (nativeShift31 A 1).cochain := g
  let F : Chain A.cochain B.cochain := f
  exact (show Chain X.cochain (chainCone31 f).cochain from {
    app i := (H.app i).prod (G.app i)
    comm i x := by
      change (B.cochain.d i (H.app i x) + F.app (i+1) (G.app i x),
          -A.cochain.d (i+1) (G.app i x)) =
        (H.app (i+1) (X.cochain.d i x), G.app (i+1) (X.cochain.d i x))
      refine Prod.ext (H.signed i x) ?_
      simpa only [actualNativeShiftOneSigned_d31] using G.comm i x })

private theorem actualNativeConeSourceFill_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeChainConeSourceFillMap_project31 {X A B : BoundedCoh R}
    {f : A ⟶ B} {g : X ⟶ nativeShift31 A 1} (H : ActualNativeConeSourceFillRows31 f g) :
    actualNativeChainConeSourceFillMap31 H ≫ actualNativeChainConeSourceProjection31 f = g := by
  apply actualNativeConeSourceFill_chain_ext31
  intro i x
  rfl

#print axioms ActualNativeConeSourceFillRows31
#print axioms actualNativeChainConeSourceFillMap31
#print axioms actualNativeChainConeSourceFillMap_project31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
