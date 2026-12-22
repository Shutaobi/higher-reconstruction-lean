import HROriginalKMNativeBaseChangeAtlasTriple
import Mathlib.AlgebraicGeometry.Gluing

/-! The given local base changes glue as native schemes. This consumes
the actual overlap/rotate data proved from the fixed old open cover and
local squares, with no assumption of a preexisting global pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X S A : Scheme.{u}} {C : Scheme.OpenCover.{0} X} {p : X ⟶ S} {q : A ⟶ S}
variable (D : ChartData C p q)

def nativeBaseChangeGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} C.I₀
      U := fun a => D.chart a.down
      V := fun ab => newPair D ab.1.down ab.2.down
      f := fun a b => newPairLeft D a.down b.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun a => newPairLeft_diagonal_iso D a.down
      t := fun a b => newPairSwap D a.down b.down
      t_id := fun a => newPairSwap_diagonal D a.down
      t' := fun a b c => newTripleRotate D a.down b.down c.down
      t_fac := fun a b c => newTripleRotate_fac D a.down b.down c.down
      cocycle := fun a b c => newTripleRotate_cocycle D a.down b.down c.down }
  f_open := fun a b => newPairLeft_open D a.down b.down

abbrev nativeBaseChanged : Scheme.{u} := (nativeBaseChangeGlueData D).glued

def nativeBaseChangeChartIncl (a : C.I₀) : D.chart a ⟶ nativeBaseChanged D :=
  (nativeBaseChangeGlueData D).ι ⟨a⟩

instance nativeBaseChangeChartIncl_open (a : C.I₀) : IsOpenImmersion (nativeBaseChangeChartIncl D a) :=
  (nativeBaseChangeGlueData D).ι_isOpenImmersion ⟨a⟩

theorem nativeBaseChangeChart_cover (x : nativeBaseChanged D) :
    ∃ (a : C.I₀) (y : D.chart a), (nativeBaseChangeChartIncl D a).base y = x := by
  obtain ⟨a, y, hy⟩ := (nativeBaseChangeGlueData D).ι_jointly_surjective x
  exact ⟨a.down, y, hy⟩

def nativeBaseChangeOpenCover : Scheme.OpenCover.{0} (nativeBaseChanged D) :=
  Scheme.Cover.mkOfCovers C.I₀ D.chart (nativeBaseChangeChartIncl D)
    (nativeBaseChangeChart_cover D) (fun a => nativeBaseChangeChartIncl_open D a)

theorem newPair_in_baseChanged (a b : C.I₀) :
    IsPullback (newPairLeft D a b) (newPairRight D a b)
      (nativeBaseChangeChartIncl D a) (nativeBaseChangeChartIncl D b) := by
  rw [← newPairSwap_left D a b]
  exact ⟨⟨((nativeBaseChangeGlueData D).vPullbackCone ⟨a⟩ ⟨b⟩).condition⟩,
    ⟨(nativeBaseChangeGlueData D).vPullbackConeIsLimit ⟨a⟩ ⟨b⟩⟩⟩

#print axioms nativeBaseChangeGlueData
#print axioms nativeBaseChangeChart_cover
#print axioms newPair_in_baseChanged

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
