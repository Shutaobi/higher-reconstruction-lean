import D5ActualOriginalSixLocalizedFaces
import D5ActualPrincipalAtlasOverlapData
import D5ActualAffineEndTopReadUnique

/-! Ordinary endomorphisms of the actual original bundle on each
nonempty finite face, as compatible families on its actual subopens.
The affine face is the original principal cut in one of its charts;
no sheaf is replaced and no derived comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))

def nativeD5OriginalFiniteFaceSelfOverlap (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    NativeOriginalAtlasOverlapData T W W := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection U s
  let a : Fin 6 := hs.choose
  have ha : a ∈ s := hs.choose_spec
  let b := nativeD5SixChartIndex a
  let R := originalSixChartRing K b
  let j : Spec R ⟶ literalSixChartScheme K := originalSixChartOpen K b
  letI : IsOpenImmersion j := nativeD5OriginalSixChartOpen K b
  let d (l : Fin 6) : R := originalSixPairFstDen K b (nativeD5SixChartIndex l)
  have incl : W ≤ U a := nativeAtlasFiniteIntersection_le U ha
  have pre : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen (∏ l ∈ s, d l) :=
    nativeAtlasFiniteIntersection_preimage_eq_principal j U s d
      (fun l _ => nativeD5OriginalSixPair_preimage K a l)
  let D := nativeActualPrincipalAtlasOverlapData T (U a) W j rfl (∏ l ∈ s, d l) pre (point a)
  exact { ring := D.ring
          j := D.j
          immersion := D.immersion
          range := D.range.trans ((inf_eq_right.mpr incl).trans (inf_idem W).symm)
          locality := D.locality }

private theorem nativeOriginalLocalEnd_eq_of_subopen_reads
    {X : Scheme.{u}} {M : X.Modules} {W : X.Opens}
    (f g : AtlasLocalEnd M W)
    (h : ∀ (V : X.Opens) (hV : V ≤ W), f.on V hV = g.on V hV) : f = g := by
  have hh : f.on = g.on := funext fun V => funext fun hV => h V hV
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      change f = g at hh
      subst g
      rfl

def nativeD5OriginalFiniteFaceOrdinaryEnd (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    AtlasLocalEnd T W ≃ NativeActualEndOnOpen T W := by
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let D : NativeOriginalAtlasOverlapData T W W := nativeD5OriginalFiniteFaceSelfOverlap K T point s hs
  exact {
    toFun := fun f => f.on W le_rfl
    invFun := fun f => (D.chartEndFromTop f).val
    left_inv := fun f => nativeOriginalLocalEnd_eq_of_subopen_reads _ _ fun V hV =>
      D.localEnd_agreeAt_of_top _ _ (D.chartEndFromTop (f.on W le_rfl)).property V hV
    right_inv := fun f => (D.chartEndFromTop f).property }

theorem nativeD5OriginalFiniteFaceOrdinaryEnd_apply (s : Finset (Fin 6)) (hs : s.Nonempty)
    (f : AtlasLocalEnd T (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) :
    nativeD5OriginalFiniteFaceOrdinaryEnd K T point s hs f =
      f.on (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) le_rfl :=
  rfl

#print axioms nativeD5OriginalFiniteFaceSelfOverlap
#print axioms nativeD5OriginalFiniteFaceOrdinaryEnd
#print axioms nativeD5OriginalFiniteFaceOrdinaryEnd_apply
end HigherReconstruction.D5ActualAffine
end
