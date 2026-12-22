import HigherReconstruction.DiagonalBRTVNativeQAcSourceRoof31
import HigherReconstruction.DiagonalBRTVNativeQAcSourceNullRefinement31

/-! For the same qAc arrow x, combine its actual source roof with the
actual source refinement of the raw obstruction on that roof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeQuasi_sourceRoofComp31 {A B C : BoundedCoh R}
    (f : A ⟶ B) (g : B ⟶ C) (hf : (quasiIso R) f) (hg : (quasiIso R) g) :
    (quasiIso R) (f ≫ g) := by
  letI : IsIso ((qAc R).map f) := qAc_inverts f hf
  letI : IsIso ((qAc R).map g) := qAc_inverts g hg
  apply (Wb_native_map_iff31 R (f ≫ g)).mp
  apply (Wb_iff_isIso_derived31 R ((chainToKb R).map (f ≫ g))).mpr
  rw [kbToDerived_on_chain, CategoryTheory.Functor.map_comp]
  infer_instance

private theorem actualNativeQAcSourceRoofNull_chainExt31 {A B : Cochain.{u,u} R}
    {f g : Chain A B} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

private theorem actualNativeQAcSourceRoofNull_zero_pre31 {A B C : BoundedCoh R}
    (p : A ⟶ B) :
    p ≫ actualNativeConePredZeroChain31 B C = actualNativeConePredZeroChain31 A C := by
  apply actualNativeQAcSourceRoofNull_chainExt31
  intro i x
  rfl

theorem actualNativeQAc_sourceRoof_refineObstructionNull31 {M A B : BoundedCoh R}
    (x : (qAc R).obj M ⟶ (qAc R).obj A) (f : A ⟶ B)
    (h : x ≫ (qAc R).map f = (qAc R).map (actualNativeConePredZeroChain31 M B)) :
    ∃ (T : BoundedCoh R) (p : T ⟶ M) (g : T ⟶ A), (quasiIso R) p ∧
      (qAc R).map p ≫ x = (qAc R).map g ∧
      NativeHomotopic (A:=T) (B:=B) (g ≫ f) (actualNativeConePredZeroChain31 T B) := by
  obtain ⟨U,p₀,g₀,hp₀,hx⟩ := actualNativeQAc_every_arrow_has_sourceRoof31 x
  have hraw : (qAc R).map (g₀ ≫ f) = (qAc R).map (actualNativeConePredZeroChain31 U B) := by
    calc
      _ = (qAc R).map g₀ ≫ (qAc R).map f := CategoryTheory.Functor.map_comp (qAc R) g₀ f
      _ = ((qAc R).map p₀ ≫ x) ≫ (qAc R).map f := by rw [hx]
      _ = (qAc R).map p₀ ≫ (qAc R).map (actualNativeConePredZeroChain31 M B) := by
        rw [CategoryTheory.Category.assoc,h]
      _ = _ := by rw [← CategoryTheory.Functor.map_comp,actualNativeQAcSourceRoofNull_zero_pre31]
  obtain ⟨T,t,ht,hn⟩ := (actualNativeQAcMapZero_iff_sourceNullRefinement31 (g₀ ≫ f)).mp hraw
  refine ⟨T,t ≫ p₀,t ≫ g₀,actualNativeQuasi_sourceRoofComp31 t p₀ ht hp₀,?_,?_⟩
  · rw [CategoryTheory.Functor.map_comp (qAc R) t p₀,CategoryTheory.Category.assoc,hx,
      ← CategoryTheory.Functor.map_comp]
  · rw [CategoryTheory.Category.assoc]
    exact hn

#print axioms actualNativeQAc_sourceRoof_refineObstructionNull31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
