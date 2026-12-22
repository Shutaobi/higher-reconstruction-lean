import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGlueData
import Mathlib.AlgebraicGeometry.Restrict

/-! Realize the two genuine overlap schemes as their actual open images
in the same glued reduced closed fibre. Their inclusion equations use
the chosen original first projections, not newly selected charts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

abbrev nativeSameFOriginalReducedCechPairToGlued :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ⟶
      nativeSameFOriginalReducedClosedFibreGlued f :=
  nativeSameFOriginalLeftReducedClosedFibrePair_left f a b ≫
    nativeSameFOriginalReducedClosedFibreGluedChartIncl f a

abbrev nativeSameFOriginalReducedCechTripleToGlued :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalReducedClosedFibreGlued f :=
  (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
    nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
      nativeSameFOriginalReducedClosedFibreGluedChartIncl f a

local instance nativeSameFOriginalReducedCechPairToGlued_open :
    IsOpenImmersion (nativeSameFOriginalReducedCechPairToGlued f a b) := by
  letI : IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) :=
    nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  letI : IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a) :=
    nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f a
  unfold nativeSameFOriginalReducedCechPairToGlued
  infer_instance

local instance nativeSameFOriginalReducedCechTripleToGlued_open :
    IsOpenImmersion (nativeSameFOriginalReducedCechTripleToGlued f a b c) := by
  let l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a c
  letI : IsOpenImmersion l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  letI : IsOpenImmersion l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a c
  letI : IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c) :=
    inferInstanceAs (IsOpenImmersion (pullback.fst l₁ l₂))
  letI : IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a) :=
    nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f a
  change IsOpenImmersion ((nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫ l₁) ≫
    nativeSameFOriginalReducedClosedFibreGluedChartIncl f a)
  infer_instance

def nativeSameFOriginalReducedCechPairImage : (nativeSameFOriginalReducedClosedFibreGlued f).Opens :=
  (nativeSameFOriginalReducedCechPairToGlued f a b).opensRange

def nativeSameFOriginalReducedCechTripleImage : (nativeSameFOriginalReducedClosedFibreGlued f).Opens :=
  (nativeSameFOriginalReducedCechTripleToGlued f a b c).opensRange

def nativeSameFOriginalReducedCechPairImageIso :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ≅
      (nativeSameFOriginalReducedCechPairImage f a b : Scheme) :=
  IsOpenImmersion.isoOfRangeEq (nativeSameFOriginalReducedCechPairToGlued f a b)
    (nativeSameFOriginalReducedCechPairImage f a b).ι
    (nativeSameFOriginalReducedCechPairImage f a b).range_ι.symm

def nativeSameFOriginalReducedCechTripleImageIso :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ≅
      (nativeSameFOriginalReducedCechTripleImage f a b c : Scheme) :=
  IsOpenImmersion.isoOfRangeEq (nativeSameFOriginalReducedCechTripleToGlued f a b c)
    (nativeSameFOriginalReducedCechTripleImage f a b c).ι
    (nativeSameFOriginalReducedCechTripleImage f a b c).range_ι.symm

theorem nativeSameFOriginalReducedCechPairImageIso_ι :
    (nativeSameFOriginalReducedCechPairImageIso f a b).hom ≫
      (nativeSameFOriginalReducedCechPairImage f a b).ι =
        nativeSameFOriginalReducedCechPairToGlued f a b :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem nativeSameFOriginalReducedCechTripleImageIso_ι :
    (nativeSameFOriginalReducedCechTripleImageIso f a b c).hom ≫
      (nativeSameFOriginalReducedCechTripleImage f a b c).ι =
        nativeSameFOriginalReducedCechTripleToGlued f a b c :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

#print axioms nativeSameFOriginalReducedCechPairImageIso_ι
#print axioms nativeSameFOriginalReducedCechTripleImageIso_ι
end HigherReconstruction.D5ActualAffine
end
