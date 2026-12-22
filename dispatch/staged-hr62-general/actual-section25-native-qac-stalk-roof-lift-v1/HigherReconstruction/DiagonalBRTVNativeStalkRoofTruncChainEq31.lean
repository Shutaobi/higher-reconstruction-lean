import HigherReconstruction.DiagonalBRTVNativeStalkRoofLinearLift31

/-! The exact equality of the two chain maps after postcomposing by
the same lower cut, not merely an equality of derived classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
open DiagonalTower DiagonalEnriched
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeStalkRoofChain_ext31 {B E : Cochain.{u,u} R}
    {f g : Chain B E} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeStalkRoofTruncChainEq31
    {M N : Coh R} {D : Cochain.{u,u} R}
    (g : Chain (StalkComplex.single M) D) (s : Chain (StalkComplex.single N) D)
    (hs : Quasi s) :
    Chain.comp (nativeGoodTruncProj31 D 0)
        (Chain.comp s (StalkComplex.morphism (actualNativeStalkRoofLinearLift31 g s hs))) =
      Chain.comp (nativeGoodTruncProj31 D 0) g := by
  apply actualNativeStalkRoofChain_ext31
  intro i x
  by_cases hi : i = 0
  · subst i
    exact actualNativeStalkRoofLinearLift_read31 g s hs x
  · have hx : x = 0 := @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M i hi) x 0
    simp only [hx, map_zero]

#print axioms actualNativeStalkRoofTruncChainEq31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
