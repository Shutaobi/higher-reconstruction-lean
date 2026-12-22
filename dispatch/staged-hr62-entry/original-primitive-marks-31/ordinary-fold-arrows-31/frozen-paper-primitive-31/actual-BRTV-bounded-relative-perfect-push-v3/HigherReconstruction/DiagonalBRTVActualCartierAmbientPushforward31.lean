import HigherReconstruction.DiagonalBRTVNativeKRestriction31
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The underlying coherent pushforward of the very same affine
Cartier fibre. It retains the underlying complexes and morphisms
via π, reflects quasi-isomorphisms, and descends the first quotient.
No ideal or equivalence with another dg enhancement is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

private theorem ambientPushforward_chain_ext31 {S : Type u} [CommRing S] {A B : BoundedCoh S}
    {f g : A ⟶ B} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have he : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at he
      subst ga
      rfl

def actualCartierAmbientPushforward31 (s : Fibre k R F) : BoundedCoh R ⥤ BoundedCoh (P k I) where
  obj := restrictNativeBounded31 s
  map f := restrictNativeChain31 s f
  map_id A := by
    let X := restrictNativeBounded31 s A
    let f : X ⟶ X := restrictNativeChain31 s (show A ⟶ A from 𝟙 A)
    change f = 𝟙 X
    exact ambientPushforward_chain_ext31 (f:=f) (g:=𝟙 X) fun _ _ => rfl
  map_comp {A B C} f g := by
    let X := restrictNativeBounded31 s A
    let Y := restrictNativeBounded31 s B
    let Z := restrictNativeBounded31 s C
    let f' : X ⟶ Y := restrictNativeChain31 s f
    let g' : Y ⟶ Z := restrictNativeChain31 s g
    let h' : X ⟶ Z := restrictNativeChain31 s (show A ⟶ C from f ≫ g)
    change h' = f' ≫ g'
    exact ambientPushforward_chain_ext31 (f:=h') (g:=f' ≫ g') fun _ _ => rfl

theorem actualCartierAmbientPushforward_quasi_iff31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (quasiIso (P k I)) ((actualCartierAmbientPushforward31 s).map f) ↔ (quasiIso R) f := by
  change DiagonalTower.Quasi (restrictNativeChain31 s f) ↔ DiagonalTower.Quasi f
  exact restrictNativeChain_quasi_iff31 s f

theorem actualCartierAmbientPushforward_inverts31 :
    (quasiIso R).IsInvertedBy (actualCartierAmbientPushforward31 s ⋙ qAc (P k I)) := by
  intro A B f hf
  exact qAc_inverts ((actualCartierAmbientPushforward31 s).map f)
    ((actualCartierAmbientPushforward_quasi_iff31 s f).mpr hf)

def actualCartierDerivedPushforward31 : FirstDerived R ⥤ FirstDerived (P k I) :=
  qAcLift (actualCartierAmbientPushforward31 s ⋙ qAc (P k I))
    (actualCartierAmbientPushforward_inverts31 s)

theorem actualCartierDerivedPushforward_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualCartierDerivedPushforward31 s).map ((qAc R).map f) =
      (qAc (P k I)).map (show restrictNativeBounded31 s A ⟶ restrictNativeBounded31 s B from
        restrictNativeChain31 s f) :=
  qAc_lift_map (actualCartierAmbientPushforward31 s ⋙ qAc (P k I))
    (actualCartierAmbientPushforward_inverts31 s) f

#print axioms actualCartierAmbientPushforward31
#print axioms actualCartierAmbientPushforward_quasi_iff31
#print axioms actualCartierAmbientPushforward_inverts31
#print axioms actualCartierDerivedPushforward31
#print axioms actualCartierDerivedPushforward_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
