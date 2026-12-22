import HigherReconstruction.DiagonalBRTVNativeConePredecessorAcyclicTarget31
import HigherReconstruction.DiagonalBRTVNativeConePredecessorNullComp31
import HigherReconstruction.DiagonalBRTVNativeConePredecessorFactorNativeNull31
import HigherReconstruction.DiagonalBRTVNativeKbTrueLeftCalculus31

/-! Convert the checked target-side equality detection for a raw zero
class to a genuine source-side null-refinement. The new source comes
from a literal predecessor to a contractible-in-cohomology target; this
does not posit an opposite calculus of fractions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open DiagonalEnriched (Acyclic)
open NativeHomotopy (NativeHomotopic native_comp_right qAc_eq_of_nativeHomotopy qAc_map_eq_iff_postHomotopy31)
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeConePredSourceNull_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

private theorem actualNativeConePredSourceNull_zero_post31 {A B C : BoundedCoh R} (u : B ⟶ C) :
    actualNativeConePredZeroChain31 A B ≫ u = actualNativeConePredZeroChain31 A C := by
  apply actualNativeConePredSourceNull_chain_ext31
  intro i x
  let U : Chain B.cochain C.cochain := u
  change U.app i 0 = 0
  exact map_zero _

private theorem actualNativeConePredSourceNull_zero_pre31 {A B C : BoundedCoh R} (u : A ⟶ B) :
    u ≫ actualNativeConePredZeroChain31 B C = actualNativeConePredZeroChain31 A C := by
  apply actualNativeConePredSourceNull_chain_ext31
  intro i x
  rfl

theorem actualNativeQAcMapZero_iff_sourceNullRefinement31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (qAc R).map f = (qAc R).map (actualNativeConePredZeroChain31 A B) ↔
    ∃ (T : BoundedCoh R) (p : T ⟶ A), (quasiIso R) p ∧
      NativeHomotopic (A:=T) (B:=B) (p ≫ f) (actualNativeConePredZeroChain31 T B) := by
  constructor
  · intro h
    obtain ⟨C,u,hu,hh⟩ := (qAc_map_eq_iff_postHomotopy31 (R:=R) f
      (actualNativeConePredZeroChain31 A B)).mp h
    rw [actualNativeConePredSourceNull_zero_post31 u] at hh
    obtain ⟨l,hl⟩ := actualNativeConePred_factorNativeNull31 f u hh
    let V := nativeShift31 (chainCone31 u) (-1)
    have hV : Acyclic V.cochain :=
      actualNativeConePredShiftMinusOne_acyclic31 (chainCone31 u) ((chainCone31_acyclic_iff u).mpr hu)
    let T := nativeShift31 (chainCone31 l) (-1)
    let p : T ⟶ A := actualNativeChainConePredecessorProjection31 l
    let j : V ⟶ B := actualNativeChainConePredecessorProjection31 u
    have hp : (quasiIso R) p := actualNativeConePred_quasi_of_acyclicTarget31 l hV
    have k : NativeHomotopic (A:=T) (B:=V) (p ≫ l) (actualNativeConePredZeroChain31 T V) :=
      actualNativeConePred_comp_nativeNull31 l
    have e : NativeHomotopic (A:=T) (B:=B) ((p ≫ l) ≫ j)
        (actualNativeConePredZeroChain31 T V ≫ j) :=
      native_comp_right (A:=T) (B:=V) (C:=B) (show Chain V.cochain B.cochain from j) k
    rw [CategoryTheory.Category.assoc, show l ≫ j = f from hl,
      actualNativeConePredSourceNull_zero_post31 j] at e
    exact ⟨T,p,hp,e⟩
  · rintro ⟨T,p,hp,hn⟩
    letI : IsIso ((qAc R).map p) := qAc_inverts p hp
    apply (cancel_epi ((qAc R).map p)).mp
    calc
      _ = (qAc R).map (p ≫ f) := (CategoryTheory.Functor.map_comp (qAc R) p f).symm
      _ = (qAc R).map (actualNativeConePredZeroChain31 T B) := qAc_eq_of_nativeHomotopy hn
      _ = _ := by rw [← CategoryTheory.Functor.map_comp, actualNativeConePredSourceNull_zero_pre31]

#print axioms actualNativeQAcMapZero_iff_sourceNullRefinement31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
