import HigherReconstruction.DiagonalBRTVNativeChainConeSourceNullFill31

/-! Rightward Hom lifting with the displayed source denominator retained.
The nullhomotopy is on precisely that source. No theorem producing this
source refinement from a qAc equality is used here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeChainConeSource_qAcFill_retains31 {M X A B : BoundedCoh R}
    (f : A ⟶ B) (s : X ⟶ M) (hs : (quasiIso R) s)
    (g : X ⟶ nativeShift31 A 1)
    (x : (qAc R).obj M ⟶ (qAc R).obj (nativeShift31 A 1))
    (hx : (qAc R).map s ≫ x = (qAc R).map g)
    (hn : ActualNativeConeSourceObstructionNull31 f g) :
    ∃ (l : X ⟶ chainCone31 f) (y : (qAc R).obj M ⟶ (qAc R).obj (chainCone31 f)),
      l ≫ actualNativeChainConeSourceProjection31 f = g ∧
      (qAc R).map s ≫ y = (qAc R).map l ∧
      y ≫ (qAc R).map (actualNativeChainConeSourceProjection31 f) = x := by
  obtain ⟨l,hl⟩ := actualNativeChainConeSource_nullFill31 f g hn
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  let y : (qAc R).obj M ⟶ (qAc R).obj (chainCone31 f) :=
    inv ((qAc R).map s) ≫ (qAc R).map l
  have hy : (qAc R).map s ≫ y = (qAc R).map l := by
    change (qAc R).map s ≫ (inv ((qAc R).map s) ≫ (qAc R).map l) = (qAc R).map l
    rw [← CategoryTheory.Category.assoc, IsIso.hom_inv_id, CategoryTheory.Category.id_comp]
  refine ⟨l,y,hl,hy,?_⟩
  apply (cancel_epi ((qAc R).map s)).mp
  calc
    _ = ((qAc R).map s ≫ y) ≫ (qAc R).map (actualNativeChainConeSourceProjection31 f) :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = (qAc R).map g := by rw [hy, ← CategoryTheory.Functor.map_comp, hl]
    _ = _ := hx.symm

theorem actualNativeChainConeSource_qAcConnectorFill_retains31 {M X A B C : BoundedCoh R}
    (f : A ⟶ B) (v : chainCone31 f ⟶ C)
    (δ : (qAc R).obj C ⟶ (qAc R).obj (nativeShift31 A 1))
    (hδ : (qAc R).map v ≫ δ = (qAc R).map (actualNativeChainConeSourceProjection31 f))
    (s : X ⟶ M) (hs : (quasiIso R) s) (g : X ⟶ nativeShift31 A 1)
    (x : (qAc R).obj M ⟶ (qAc R).obj (nativeShift31 A 1))
    (hx : (qAc R).map s ≫ x = (qAc R).map g)
    (hn : ActualNativeConeSourceObstructionNull31 f g) :
    ∃ (b₀ : X ⟶ C) (b : (qAc R).obj M ⟶ (qAc R).obj C),
      (qAc R).map s ≫ b = (qAc R).map b₀ ∧ b ≫ δ = x := by
  obtain ⟨l,y,_,hy,hx'⟩ := actualNativeChainConeSource_qAcFill_retains31 f s hs g x hx hn
  refine ⟨l ≫ v, y ≫ (qAc R).map v, ?_, ?_⟩
  · rw [← CategoryTheory.Category.assoc, hy, CategoryTheory.Functor.map_comp]
  · rw [CategoryTheory.Category.assoc, hδ, hx']

#print axioms actualNativeChainConeSource_qAcFill_retains31
#print axioms actualNativeChainConeSource_qAcConnectorFill_retains31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
