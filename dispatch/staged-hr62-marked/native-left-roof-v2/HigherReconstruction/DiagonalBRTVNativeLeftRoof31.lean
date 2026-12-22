import HigherReconstruction.DiagonalBRTVNativeHomotopyPushoutQuasi31

/-! Every arrow of the actual first localization has a native left roof.
The composition step uses the literal homotopy pushout and its actual
quasi-isomorphism from the target of the second leg. No roof representative
or calculus of fractions is assumed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeLeftRoof31
open CategoryTheory
open DiagonalTower (Chain Quasi)
open NativePushout31 (pushout31 pushInA31 pushInB31 pushInB_quasi31 pushout_qAc_square31)
universe u
variable {R : Type u} [CommRing R]

private theorem quasi_id (A : BoundedCoh R) : (quasiIso R) (𝟙 A) := by
  change Quasi (Chain.id A.cochain)
  constructor
  · intro i x hx
    refine ⟨x, hx, 0, ?_⟩
    change x + A.cochain.d i 0 = x
    rw [map_zero, add_zero]
  · rintro i x _ ⟨a,ha⟩
    exact ⟨a,ha⟩

private theorem quasi_comp {A B C : BoundedCoh R} (f : A ⟶ B) (g : B ⟶ C)
    (hf : (quasiIso R) f) (hg : (quasiIso R) g) : (quasiIso R) (f ≫ g) := by
  let F : Chain A.cochain B.cochain := f
  let G : Chain B.cochain C.cochain := g
  change Quasi F at hf
  change Quasi G at hg
  change Quasi (Chain.comp G F)
  constructor
  · intro n y hy
    obtain ⟨b,hb,v,hv⟩ := hg.lift n y hy
    obtain ⟨a,ha,u,hu⟩ := hf.lift n b hb
    refine ⟨a, ha, G.app n u + v, ?_⟩
    change G.app (n+1) (F.app (n+1) a) + C.cochain.d n (G.app n u + v) = y
    rw [map_add, G.comm, ← add_assoc, ← map_add, hu, hv]
  · intro n a ha h
    have hFa : B.cochain.d (n+1) (F.app (n+1) a) = 0 := by
      rw [F.comm, ha, map_zero]
    exact hf.detect n a ha (hg.detect n _ hFa h)

/-- Native left fraction, stated without choosing an inverse. -/
def RoofAt {A B : BoundedCoh R} (f : (qAc R).obj A ⟶ (qAc R).obj B) : Prop :=
  ∃ (U : BoundedCoh R) (a : A ⟶ U) (s : B ⟶ U), (quasiIso R) s ∧
    f ≫ (qAc R).map s = (qAc R).map a

theorem roofAt_comp {A B C : BoundedCoh R} (f : (qAc R).obj A ⟶ (qAc R).obj B)
    (g : (qAc R).obj B ⟶ (qAc R).obj C) (hf : RoofAt f) (hg : RoofAt g) : RoofAt (f ≫ g) := by
  obtain ⟨U,a,s,hs,hfs⟩ := hf
  obtain ⟨V,b,t,ht,hgt⟩ := hg
  let S : Chain B.cochain U.cochain := s
  let B' : Chain B.cochain V.cochain := b
  let P := pushout31 S B'
  let jU : U ⟶ P := pushInA31 S B'
  let jV : V ⟶ P := pushInB31 S B'
  have hJV : (quasiIso R) jV := pushInB_quasi31 S B' hs
  have hsquare : (qAc R).map b ≫ (qAc R).map jV =
      (qAc R).map s ≫ (qAc R).map jU := pushout_qAc_square31 S B'
  refine ⟨P, a ≫ jU, t ≫ jV, quasi_comp t jV ht hJV, ?_⟩
  calc
    (f ≫ g) ≫ (qAc R).map (t ≫ jV) =
        f ≫ (g ≫ (qAc R).map t) ≫ (qAc R).map jV := by
      simp only [Functor.map_comp, Category.assoc]
    _ = f ≫ ((qAc R).map s ≫ (qAc R).map jU) := by rw [hgt, hsquare]
    _ = (qAc R).map (a ≫ jU) := by rw [← Category.assoc, hfs, Functor.map_comp]

abbrev objects (R : Type u) [CommRing R] :=
  Localization.Construction.objEquiv (quasiIso R)

def Roof (R : Type u) [CommRing R] : MorphismProperty (FirstDerived R) :=
  fun X Y f => RoofAt (A:=(objects R).symm X) (B:=(objects R).symm Y)
    (eqToHom ((objects R).right_inv X) ≫ f ≫ eqToHom ((objects R).right_inv Y).symm)

theorem roof_on_native {A B : BoundedCoh R} (f : (qAc R).obj A ⟶ (qAc R).obj B) :
    (Roof R) f ↔ RoofAt f := by
  change RoofAt (eqToHom (rfl : (qAc R).obj A = (qAc R).obj A) ≫ f ≫
    eqToHom (rfl : (qAc R).obj B = (qAc R).obj B)) ↔ RoofAt f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

instance roof_stable (R : Type u) [CommRing R] : (Roof R).IsStableUnderComposition where
  comp_mem := by
    intro X Y Z f g hf hg
    obtain ⟨A,rfl⟩ := (objects R).surjective X
    obtain ⟨B,rfl⟩ := (objects R).surjective Y
    obtain ⟨C,rfl⟩ := (objects R).surjective Z
    exact (roof_on_native (A:=A) (B:=C) (f ≫ g)).2
      (roofAt_comp f g ((roof_on_native (A:=A) (B:=B) f).1 hf)
        ((roof_on_native (A:=B) (B:=C) g).1 hg))

theorem roof_top (R : Type u) [CommRing R] : Roof R = ⊤ := by
  apply Localization.Construction.morphismProperty_is_top (W:=quasiIso R)
  · intro A B f
    apply (roof_on_native (A:=A) (B:=B) ((qAc R).map f)).2
    refine ⟨B, f, 𝟙 B, quasi_id B, ?_⟩
    rw [(qAc R).map_id B, Category.comp_id]
  · intro A B w hw
    apply (roof_on_native (A:=B) (B:=A) (Localization.Construction.wInv w hw)).2
    refine ⟨B, 𝟙 B, w, hw, ?_⟩
    exact (Localization.Construction.wIso w hw).inv_hom_id.trans ((qAc R).map_id B).symm

theorem every_arrow_has_native_left_roof {A B : BoundedCoh R}
    (f : (qAc R).obj A ⟶ (qAc R).obj B) : RoofAt f := by
  apply (roof_on_native f).1
  rw [roof_top]
  exact MorphismProperty.top_apply f

#print axioms roofAt_comp
#print axioms roof_on_native
#print axioms roof_top
#print axioms every_arrow_has_native_left_roof
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeLeftRoof31
end
