import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHRawBar
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHBinaryProjection
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferFirstProjection

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- Minimal model over the literal ordinary quotient, with the *same* up arrow
as the local strictly unital transfer. No higher operation is supplied anew. -/
def originalPeifferMinimal51 : HHBarMap.Model k F.frame.I W.words.fragment.H0 where
  g := F.frame.wt
  u := F.frame.unit
  m := F.m
  proj := ((basis W).model (augmentation W)).proj.comp (unary F.up.f)
  nonpos := originalPeifferMinimalNonpositive51 W F
  grade w _ := F.minimal.grade w
  unitGrade := F.unit.degree
  unitUnary := F.unit.closed
  unitLeft := F.unit.left
  unitRight := F.unit.right
  unitHigher := F.unit.higher
  projUnit := by
    change ((basis W).model (augmentation W)).proj
      (unary F.up.f (Finsupp.single F.frame.unit 1)) = 1
    rw [unary_single, F.up.strict.unit]
    exact ((basis W).model (augmentation W)).projUnit
  projGrade a ha := by
    change ((basis W).model (augmentation W)).proj
      (unary F.up.f (Finsupp.single a 1)) = 0
    obtain ⟨v,hv⟩ := F.grade a
    rw [originalPeifferFirstProjection51, hv,
      DFinsupp.single_eq_of_ne (show (0 : ℤ) ≠ F.frame.wt a + 1 by omega), map_zero]
  projUnary a := by rw [F.minimal.unary a, map_zero]
  projPair a b ha _ := originalPeifferProjPair51 W (hW := (originalPeifferLive51 W).property)
    (P₀ := originalPeifferCoordinates51 W) F a b ha
  square := ContactDescent.Small.Minimal.full F.frame.wt F.m F.minimal

def originalPeifferTransition51 :
    HHArityCone.Transition (originalPeifferMinimal51 W F) ((basis W).model (augmentation W)) where
  f := F.up.f
  grade := by
    intro w hw b hb
    change (basis W).g b = degree F.frame.wt w
    exact (originalPeifferWeight51 W b).symm.trans (F.up.grade w hw b hb)
  strict := F.up.strict
  id0 a _ := by
    change ((basis W).model (augmentation W)).proj (F.up.f [a]) =
      ((basis W).model (augmentation W)).proj (unary F.up.f (Finsupp.single a 1))
    rw [unary_single]
  amap := by
    change ((basis W).model (augmentation W)).b.comp (expand F.up.f) =
      (expand F.up.f).comp (insertionBar F.frame.wt F.m)
    rw [← originalPeifferRawBar51 W, ← F.bar]
    exact F.up.chain.symm

#print axioms originalPeifferMinimal51
#print axioms originalPeifferTransition51
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
