import HigherReconstruction.DiagonalBRTVNativeKbHasShift31
import HigherReconstruction.DiagonalBRTVNativeKbIntegralShiftMap31

/-! Addition of literal bounded cochain maps is compatible with the
same native homotopy relation. The already installed shift reads
exactly that sum on K^b representatives, without presupposing a
Preadditive structure on the quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

def actualNativeBoundedChainAdd31 (f g : A ⟶ B) : A ⟶ B := by
  let F : Chain A.cochain B.cochain := f
  let G : Chain A.cochain B.cochain := g
  exact (show Chain A.cochain B.cochain from {
    app i := F.app i + G.app i
    comm i x := by
      change B.cochain.d i (F.app i x + G.app i x) =
        F.app (i+1) (A.cochain.d i x) + G.app (i+1) (A.cochain.d i x)
      rw [map_add, F.comm, G.comm] })

theorem actualNativeHomotopy_add31 {f f' g g' : A ⟶ B}
    (h : homotopyRel R f f') (h' : homotopyRel R g g') :
    homotopyRel R (actualNativeBoundedChainAdd31 f g) (actualNativeBoundedChainAdd31 f' g') := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨J,hJ⟩ := h'
  refine ⟨fun i => H i + J i,?_⟩
  intro i x
  change (f.app (i+1) x + g.app (i+1) x) - (f'.app (i+1) x + g'.app (i+1) x) =
    B.cochain.d i (H i x + J i x) +
      (H (i+1) (A.cochain.d (i+1) x) + J (i+1) (A.cochain.d (i+1) x))
  rw [map_add]
  calc
    _ = (f.app (i+1) x - f'.app (i+1) x) +
          (g.app (i+1) x - g'.app (i+1) x) := by abel
    _ = _ := by rw [hH i x, hJ i x]; abel

theorem actualNativeKbRepAdd_wellDefined31 {f f' g g' : A ⟶ B}
    (h : (chainToKb R).map f = (chainToKb R).map f')
    (h' : (chainToKb R).map g = (chainToKb R).map g') :
    (chainToKb R).map (actualNativeBoundedChainAdd31 f g) =
      (chainToKb R).map (actualNativeBoundedChainAdd31 f' g') :=
  (chainToKb_map_eq_iff _ _).mpr
    (actualNativeHomotopy_add31 ((chainToKb_map_eq_iff _ _).mp h) ((chainToKb_map_eq_iff _ _).mp h'))

private theorem actualNativeRepAdd_chainExt31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeShiftChain_add31 (r : ℤ) (f g : A ⟶ B) :
    (nativeShiftBoundedFunctor31 R r).map (actualNativeBoundedChainAdd31 f g) =
      actualNativeBoundedChainAdd31
        ((nativeShiftBoundedFunctor31 R r).map f) ((nativeShiftBoundedFunctor31 R r).map g) := by
  apply actualNativeRepAdd_chainExt31
  intro i x
  rfl

theorem actualNativeKbInstalledShiftRepAdd31 (r : ℤ) (f g : A ⟶ B) :
    (actualNativeKbInstalledShiftFunctor31 R r).map
        ((chainToKb R).map (actualNativeBoundedChainAdd31 f g)) =
      (chainToKb R).map (actualNativeBoundedChainAdd31
        ((nativeShiftBoundedFunctor31 R r).map f) ((nativeShiftBoundedFunctor31 R r).map g)) := by
  exact (actualNativeKbIntegralShift_map_chain31 r (actualNativeBoundedChainAdd31 f g)).trans
    (congrArg (fun h : (nativeShiftBoundedFunctor31 R r).obj A ⟶
      (nativeShiftBoundedFunctor31 R r).obj B => (chainToKb R).map h)
      (actualNativeShiftChain_add31 r f g))

#print axioms actualNativeBoundedChainAdd31
#print axioms actualNativeHomotopy_add31
#print axioms actualNativeKbRepAdd_wellDefined31
#print axioms actualNativeShiftChain_add31
#print axioms actualNativeKbInstalledShiftRepAdd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
