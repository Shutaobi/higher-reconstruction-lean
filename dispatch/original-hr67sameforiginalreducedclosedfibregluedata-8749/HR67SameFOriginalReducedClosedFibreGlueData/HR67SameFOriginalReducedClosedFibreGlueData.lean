import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairDiagonal
import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairSwapDiagonal
import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTripleCocycle
import Mathlib.AlgebraicGeometry.Gluing

/-! Glue the literal reductions of the original affine closed-fibre
charts along the actual V_ab. This constructs the scheme; the comparison
to the original F and the local reduction identification are separate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFOriginalReducedGluePairLeftOpen (a b : Fin (nativeSameFFiniteAffineSize X)) :
    IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) :=
  nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b

def nativeSameFOriginalReducedClosedFibreGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} (Fin (nativeSameFFiniteAffineSize X))
      U := fun a => nativeSameFOriginalReducedClosedFibrePairVertex f a.down
      V := fun ab => nativeSameFOriginalLeftReducedClosedFibrePair f ab.1.down ab.2.down
      f := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_left f a.down b.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun a => nativeSameFOriginalLeftReducedClosedFibrePair_left_diagonal_iso f a.down
      t := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_swap f a.down b.down
      t_id := fun a => nativeSameFOriginalLeftReducedClosedFibrePair_swap_diagonal f a.down
      t' := fun a b c => nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a.down b.down c.down
      t_fac := fun a b c => nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fac f a.down b.down c.down
      cocycle := fun a b c => nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_cocycle f a.down b.down c.down }
  f_open := fun a b => nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a.down b.down

abbrev nativeSameFOriginalReducedClosedFibreGlued : Scheme.{u} :=
  (nativeSameFOriginalReducedClosedFibreGlueData f).glued

def nativeSameFOriginalReducedClosedFibreGluedChartIncl (a : Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFOriginalReducedClosedFibrePairVertex f a ⟶ nativeSameFOriginalReducedClosedFibreGlued f :=
  (nativeSameFOriginalReducedClosedFibreGlueData f).ι ⟨a⟩

theorem nativeSameFOriginalReducedClosedFibreGluedChartIncl_open (a : Fin (nativeSameFFiniteAffineSize X)) :
    IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a) :=
  (nativeSameFOriginalReducedClosedFibreGlueData f).ι_isOpenImmersion ⟨a⟩

theorem nativeSameFOriginalReducedClosedFibreGluedChart_cover (x : nativeSameFOriginalReducedClosedFibreGlued f) :
    ∃ (a : Fin (nativeSameFFiniteAffineSize X)) (y : nativeSameFOriginalReducedClosedFibrePairVertex f a),
      (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base y = x := by
  obtain ⟨a, y, hy⟩ := (nativeSameFOriginalReducedClosedFibreGlueData f).ι_jointly_surjective x
  exact ⟨a.down, y, hy⟩

def nativeSameFOriginalReducedClosedFibreGluedOpenCover :
    Scheme.OpenCover.{0} (nativeSameFOriginalReducedClosedFibreGlued f) :=
  Scheme.Cover.mkOfCovers (Fin (nativeSameFFiniteAffineSize X))
    (nativeSameFOriginalReducedClosedFibrePairVertex f)
    (nativeSameFOriginalReducedClosedFibreGluedChartIncl f)
    (nativeSameFOriginalReducedClosedFibreGluedChart_cover f)
    (nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f)

theorem nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback
    (a b : Fin (nativeSameFFiniteAffineSize X)) :
    IsPullback (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b)
      (nativeSameFOriginalLeftReducedClosedFibrePair_right f a b)
      (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a)
      (nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) := by
  rw [← nativeSameFOriginalLeftReducedClosedFibrePair_swap_left f a b]
  exact ⟨⟨((nativeSameFOriginalReducedClosedFibreGlueData f).vPullbackCone ⟨a⟩ ⟨b⟩).condition⟩,
    ⟨(nativeSameFOriginalReducedClosedFibreGlueData f).vPullbackConeIsLimit ⟨a⟩ ⟨b⟩⟩⟩

#print axioms nativeSameFOriginalReducedClosedFibreGlueData
#print axioms nativeSameFOriginalReducedClosedFibreGluedOpenCover
#print axioms nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback
end HigherReconstruction.D5ActualAffine
end
