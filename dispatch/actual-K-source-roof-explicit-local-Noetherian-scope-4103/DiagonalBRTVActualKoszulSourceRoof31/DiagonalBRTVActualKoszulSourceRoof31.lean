import HigherReconstruction.DiagonalBRTVActualKoszulSurjReplacement31
import HigherReconstruction.DiagonalBRTVActualKoszulStrictPullback31

/-! Native source-denominator roofs for the actual bounded strict K
localization. Composition uses the literal ker(f−s) pullback of
surjective quasis; inverses use an actual acyclic cover of their
target and the checked original q31 inverse readback. This is a
coverage theorem on every actual q31 arrow, not yet equality
detection or a claim about an external derived category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

def NativeKoszulAcyclicCovers31 (F : P k I) : Prop :=
  ∀ B : KoszulBounded31 F, ∃ W : KoszulBounded31 F, ∃ b : W ⟶ B,
    DiagonalEnriched.Acyclic W.base.cochain ∧ ∀ i, Function.Surjective (b.val.app i)

def NativeKoszulSourceRoofAt31 {A B : KoszulBounded31 F}
    (x : (q31 F).obj A ⟶ (q31 F).obj B) : Prop :=
  ∃ U : KoszulBounded31 F, ∃ s : U ⟶ A, ∃ a : U ⟶ B, quasi31 F s ∧
    (∀ i, Function.Surjective (s.val.app i)) ∧ (q31 F).map s ≫ x = (q31 F).map a

variable [IsNoetherianRing (P k I)]

theorem nativeKoszulSourceRoofAt_comp31 {A B C : KoszulBounded31 F}
    (x : (q31 F).obj A ⟶ (q31 F).obj B) (y : (q31 F).obj B ⟶ (q31 F).obj C)
    (hx : NativeKoszulSourceRoofAt31 x) (hy : NativeKoszulSourceRoofAt31 y) :
    NativeKoszulSourceRoofAt31 (x ≫ y) := by
  obtain ⟨U,s,a,hs,hsO,hsx⟩ := hx
  obtain ⟨V,t,b,ht,htO,hty⟩ := hy
  let P := nativeKoszulStrictPullback31 a t
  let l := nativeKoszulStrictPullback_left31 a t
  let r := nativeKoszulStrictPullback_right31 a t
  have hl : quasi31 F l := nativeKoszulStrictPullback_quasi31 a t htO ht
  have hlO (i : ℤ) : Function.Surjective (l.val.app i) := nativeKoszulStrictPullback_surj31 a t htO i
  have hq : (q31 F).map l ≫ (q31 F).map a = (q31 F).map r ≫ (q31 F).map t := by
    rw [← (q31 F).map_comp,← (q31 F).map_comp]
    exact congrArg ((q31 F).map) (nativeKoszulStrictPullback_comm31 a t)
  refine ⟨P,l ≫ s,r ≫ b,(show Quasi s.val from hs).comp hl,fun i => (hsO i).comp (hlO i),?_⟩
  calc
    (q31 F).map (l ≫ s) ≫ (x ≫ y) = (q31 F).map l ≫ ((q31 F).map s ≫ x) ≫ y := by
      simp only [Functor.map_comp,Category.assoc]
    _ = ((q31 F).map l ≫ (q31 F).map a) ≫ y := by rw [hsx,Category.assoc]
    _ = (q31 F).map r ≫ ((q31 F).map t ≫ y) := by rw [hq,Category.assoc]
    _ = (q31 F).map (r ≫ b) := by rw [hty,Functor.map_comp]

abbrev nativeKoszulRoofObjs31 (F : P k I) :=
  Localization.Construction.objEquiv (quasi31 F)

def NativeKoszulSourceRoof31 (F : P k I) : MorphismProperty (derived31 F) :=
  fun X Y f => NativeKoszulSourceRoofAt31
    (A:=(nativeKoszulRoofObjs31 F).symm X) (B:=(nativeKoszulRoofObjs31 F).symm Y)
    (eqToHom ((nativeKoszulRoofObjs31 F).right_inv X) ≫ f ≫
      eqToHom ((nativeKoszulRoofObjs31 F).right_inv Y).symm)

omit [IsNoetherianRing (P k I)] in
theorem nativeKoszulSourceRoof_onNative31 {A B : KoszulBounded31 F}
    (x : (q31 F).obj A ⟶ (q31 F).obj B) :
    NativeKoszulSourceRoof31 F x ↔ NativeKoszulSourceRoofAt31 x := by
  change NativeKoszulSourceRoofAt31
    (eqToHom (rfl : (q31 F).obj A = (q31 F).obj A) ≫ x ≫
      eqToHom (rfl : (q31 F).obj B = (q31 F).obj B)) ↔ NativeKoszulSourceRoofAt31 x
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

instance nativeKoszulSourceRoof_stable31 (F : P k I) : (NativeKoszulSourceRoof31 F).IsStableUnderComposition where
  comp_mem := by
    intro X Y Z f g hf hg
    obtain ⟨A,rfl⟩ := (nativeKoszulRoofObjs31 F).surjective X
    obtain ⟨B,rfl⟩ := (nativeKoszulRoofObjs31 F).surjective Y
    obtain ⟨C,rfl⟩ := (nativeKoszulRoofObjs31 F).surjective Z
    exact (nativeKoszulSourceRoof_onNative31 (A:=A) (B:=C) (f≫g)).2
      (nativeKoszulSourceRoofAt_comp31 f g
        ((nativeKoszulSourceRoof_onNative31 (A:=A) (B:=B) f).1 hf)
        ((nativeKoszulSourceRoof_onNative31 (A:=B) (B:=C) g).1 hg))

omit [IsNoetherianRing (P k I)] in
private theorem nativeKoszulRoof_quasi_id31 (A : KoszulBounded31 F) : quasi31 F (𝟙 A) := by
  change Quasi (Chain.id A.base.cochain)
  constructor
  · intro n x hx
    refine ⟨x,hx,0,?_⟩
    change x + A.base.cochain.d n 0 = x
    rw [map_zero,add_zero]
  · intro _ _ _ h
    exact h

theorem nativeKoszulSourceRoof_top31 (hCov : NativeKoszulAcyclicCovers31 F) :
    NativeKoszulSourceRoof31 F = ⊤ := by
  apply Localization.Construction.morphismProperty_is_top (W:=quasi31 F)
  · intro A B f
    apply (nativeKoszulSourceRoof_onNative31 (A:=A) (B:=B) ((q31 F).map f)).2
    refine ⟨A,𝟙 A,f,nativeKoszulRoof_quasi_id31 A,fun _ x => ⟨x,rfl⟩,?_⟩
    rw [(q31 F).map_id,Category.id_comp]
  · intro A B s hs
    let v := Localization.Construction.wInv s hs
    apply (nativeKoszulSourceRoof_onNative31 (A:=B) (B:=A) v).2
    obtain ⟨W,b,hW,hb⟩ := hCov B
    let g := nativeKoszulSurjReplacement31 s b
    let p := nativeKoszulProd_fst31 A W
    have hg : quasi31 F g := nativeKoszulSurjReplacement_quasi31 s b hs hW
    refine ⟨nativeKoszulProd31 A W,g,p,hg,nativeKoszulSurjReplacement_onto31 s b hb,?_⟩
    letI : IsIso ((q31 F).map s) := q31_inverts (F:=F) s hs
    letI : IsIso ((q31 F).map g) := q31_inverts (F:=F) g hg
    have hv : (q31 F).map s ≫ v = 𝟙 ((q31 F).obj A) :=
      (Localization.Construction.wIso s hs).hom_inv_id
    have he : inv ((q31 F).map s) = v := by
      calc
        _ = inv ((q31 F).map s) ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = inv ((q31 F).map s) ≫ ((q31 F).map s ≫ v) := by rw [hv]
        _ = _ := IsIso.inv_hom_id_assoc _ _
    have hInv : inv ((q31 F).map s) = inv ((q31 F).map g) ≫ (q31 F).map p :=
      nativeKoszulSurjReplacement_inverse31 s b hs hW
    change (q31 F).map g ≫ v = (q31 F).map p
    rw [← he,hInv,IsIso.hom_inv_id_assoc]

theorem nativeKoszul_every_arrow_has_source_roof31 (hCov : NativeKoszulAcyclicCovers31 F)
    {A B : KoszulBounded31 F} (x : (q31 F).obj A ⟶ (q31 F).obj B) :
    NativeKoszulSourceRoofAt31 x := by
  apply (nativeKoszulSourceRoof_onNative31 x).1
  rw [nativeKoszulSourceRoof_top31 hCov]
  exact MorphismProperty.top_apply x

#print axioms nativeKoszulSourceRoofAt_comp31
#print axioms nativeKoszulSourceRoof_top31
#print axioms nativeKoszul_every_arrow_has_source_roof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
