import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization
import HigherReconstruction.DiagonalBRTVNativeBoundedShift31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded
import HigherReconstruction.DiagonalBRTVSYStalkStalkComplex

/-! An actual signed shift of the chosen coherent stalk is supported
in degree -r. If that degree is below the given source support, all
strict maps to this very shifted object agree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeShiftedStalk_disjoint_chain_ext31 {A B : Cochain.{u,u} R}
    {f g : Chain A B} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeShiftedStalk_chainHom_subsingleton31 (P : BoundedCoh R) (C : Coh R)
    (r : ℤ) (hr : -r < P.lower) :
    Subsingleton (P ⟶ nativeShift31 (SYStalk.StalkBounded.object C) r) := by
  constructor
  intro f g
  let Y := nativeShift31 (SYStalk.StalkBounded.object C) r
  let f' : Chain P.cochain Y.cochain := f
  let g' : Chain P.cochain Y.cochain := g
  change f' = g'
  apply actualNativeShiftedStalk_disjoint_chain_ext31
  intro i x
  by_cases hi : i+r = 0
  · have hP : Subsingleton (P.cochain.X i) := P.outside i (.inl (by omega))
    have hx : x = 0 := @Subsingleton.elim _ hP x 0
    simp only [hx, map_zero]
  · have hY : Subsingleton (Y.cochain.X i) := by
      change Subsingleton ((SYStalk.StalkComplex.single C).X (i+r))
      exact SYStalk.StalkComplex.nonzero_degree_trivial C (i+r) hi
    exact @Subsingleton.elim _ hY _ _

#print axioms actualNativeShiftedStalk_chainHom_subsingleton31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
