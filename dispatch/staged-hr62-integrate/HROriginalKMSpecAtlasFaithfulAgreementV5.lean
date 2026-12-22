import HROriginalKMSpecOverlapDenseAgreement
import HROriginalKMSpecFaithfulAway

/-! If the target's literal affine intersections are closed in the
relative affine products, equal reads on an injective restriction
of an affine source imply equality of its two actual scheme arrows. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecAtlasFaithfulAgreement

open HROriginalKMSpecOverlapDenseAgreement HROriginalKMSpecFaithfulAway
universe u v

structure PairData {R A B : CommRingCat.{u}} {Y : Scheme.{u}}
    (j : Spec A ⟶ Y) (k : Spec B ⟶ Y) (f : R ⟶ A) (g : R ⟶ B) where
  C : CommRingCat.{u}
  P : CommRingCat.{u}
  a : A ⟶ C
  b : B ⟶ C
  aP : A ⟶ P
  bP : B ⟶ P
  actual : IsPullback (Spec.map a) (Spec.map b) j k
  product : IsPushout f g aP bP
  toOverlap : P ⟶ C
  reads_a : aP ≫ toOverlap = a
  reads_b : bP ≫ toOverlap = b
  surjective : Function.Surjective toOverlap.hom

structure Data (R : CommRingCat.{u}) {Y : Scheme.{u}} (p : Y ⟶ Spec R) where
  I : Type v
  charts : I → CommRingCat.{u}
  incl : ∀ j, Spec (charts j) ⟶ Y
  incl_open : ∀ j, IsOpenImmersion (incl j)
  covers : ∀ y : Y, ∃ (j : I) (x : Spec (charts j)), (incl j).base x = y
  scalar : ∀ j, R ⟶ charts j
  over : ∀ j, incl j ≫ p = Spec.map (scalar j)
  pair : ∀ j k, PairData (incl j) (incl k) (scalar j) (scalar k)

variable {R E F : CommRingCat.{u}} {Y : Scheme.{u}} {p : Y ⟶ Spec R} (T : Data.{u,v} R p)
variable (f g : Spec E ⟶ Y) (hbase : f ≫ p = g ≫ p)
variable (d : E ⟶ F) (hd : Function.Injective d.hom)
variable (hsmall : Spec.map d ≫ f = Spec.map d ≫ g)

private theorem factor_principal_left (v : E) (a : T.I) [IsOpenImmersion (T.incl a)]
    (h : PrimeSpectrum.basicOpen v ≤ f ⁻¹ᵁ (T.incl a).opensRange) :
    Set.range (specPrincipalIncl (A := E) v ≫ f).base ⊆ Set.range (T.incl a).base := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.comp_base_apply]
  have hx : (specPrincipalIncl (A := E) v).base x ∈ PrimeSpectrum.basicOpen v := by
    change (specPrincipalIncl (A := E) v).base x ∈ (↑(PrimeSpectrum.basicOpen v) : Set (PrimeSpectrum E))
    rw [← specPrincipalIncl_range]
    exact ⟨x, rfl⟩
  exact h hx

include hbase hd hsmall in
private theorem restrict_right (v : E) (a b : T.I)
    [IsOpenImmersion (T.incl a)] [IsOpenImmersion (T.incl b)]
    (ha : PrimeSpectrum.basicOpen v ≤ f ⁻¹ᵁ (T.incl a).opensRange)
    (hb : PrimeSpectrum.basicOpen v ≤ g ⁻¹ᵁ (T.incl b).opensRange) :
    specPrincipalIncl (A := E) v ≫ f = specPrincipalIncl (A := E) v ≫ g := by
  let s := specPrincipalIncl (A := E) v
  let x := IsOpenImmersion.lift (T.incl a) (s ≫ f) (factor_principal_left T f v a ha)
  let y := IsOpenImmersion.lift (T.incl b) (s ≫ g) (factor_principal_left T g v b hb)
  have hx : x ≫ T.incl a = s ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hy : y ≫ T.incl b = s ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hxy : x ≫ Spec.map (T.scalar a) = y ≫ Spec.map (T.scalar b) := by
    calc
      _ = (s ≫ f) ≫ p := by rw [← T.over a, ← Category.assoc x, hx]
      _ = (s ≫ g) ≫ p := by simp only [Category.assoc, hbase]
      _ = _ := by rw [← T.over b, ← Category.assoc y, hy]
  let w := principalSpecRead d v
  have localH : (w ≫ x) ≫ T.incl a = (w ≫ y) ≫ T.incl b := by
    calc
      _ = (w ≫ s) ≫ f := by simp only [Category.assoc, hx]
      _ = (w ≫ s) ≫ g := by
        change (principalSpecRead d v ≫ specPrincipalIncl (A := E) v) ≫ f =
          (principalSpecRead d v ≫ specPrincipalIncl (A := E) v) ≫ g
        rw [principalSpecRead_square, Category.assoc, Category.assoc, hsmall]
      _ = _ := by simp only [Category.assoc, hy]
  let P := T.pair a b
  exact hx.symm.trans ((affineCharts_agree_of_faithful_restriction P.product P.toOverlap P.reads_a P.reads_b P.surjective
    _ _ P.actual x y hxy w (principalSpecRead_appTop_injective d v hd) localH).trans hy)

include T hbase hd hsmall in
theorem affineSource_maps_agree :
    f = g := by
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨a, fa, hfa⟩ := T.covers (f.base x)
  obtain ⟨b, gb, hgb⟩ := T.covers (g.base x)
  letI : IsOpenImmersion (T.incl a) := T.incl_open a
  letI : IsOpenImmersion (T.incl b) := T.incl_open b
  let W : (Spec E).Opens := (f ⁻¹ᵁ (T.incl a).opensRange) ⊓ (g ⁻¹ᵁ (T.incl b).opensRange)
  have hx : x ∈ W := ⟨⟨fa, hfa⟩, ⟨gb, hgb⟩⟩
  obtain ⟨w, ⟨U₁, hU₁, hUw⟩, hxw, hw⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := E)).exists_subset_of_mem_open hx W.isOpen
  obtain ⟨v, rfl⟩ := hU₁
  let U : Opens (PrimeSpectrum E) := PrimeSpectrum.basicOpen v
  let Us : (Spec E).Opens := U
  have hU : (↑U : Set (PrimeSpectrum E)) = w := hUw
  have hxv : (x : PrimeSpectrum E) ∈ U := by
    change (x : PrimeSpectrum E) ∈ (↑U : Set (PrimeSpectrum E))
    rw [hU]
    exact hxw
  have hUV : Us ≤ W := by
    intro z hz
    have hz' : (z : PrimeSpectrum E) ∈ (↑U : Set (PrimeSpectrum E)) := hz
    rw [hU] at hz'
    exact hw hz'
  have ha : Us ≤ f ⁻¹ᵁ (T.incl a).opensRange := fun _ hy => (hUV hy).1
  have hb : Us ≤ g ⁻¹ᵁ (T.incl b).opensRange := fun _ hy => (hUV hy).2
  let s := specPrincipalIncl (A := E) v
  letI : IsOpenImmersion s := specPrincipalIncl_open (A := E) v
  have hS : Set.range s.base = (↑Us : Set (Spec E)) := specPrincipalIncl_range (A := E) v
  have hr : Set.range s.base = Set.range Us.ι.base := hS.trans (Scheme.Opens.range_ι Us).symm
  let e := IsOpenImmersion.isoOfRangeEq s Us.ι hr
  have hr' : e.hom ≫ Us.ι = s := IsOpenImmersion.isoOfRangeEq_hom_fac s Us.ι hr
  refine ⟨Us, hxv, ?_⟩
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, hr', ← Category.assoc, hr']
  exact restrict_right T f g hbase d hd hsmall v a b ha hb

#print axioms affineSource_maps_agree

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecAtlasFaithfulAgreement
