import HigherReconstruction.HRMarkedCFActualRefillPackedPhase31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledOuterPrefixes31
import HigherReconstruction.HRMarkedCFOriginalS2PackedMarkedWord31

/-! A true refilled outer edge acts on the actual inner degree row:
when marked, hit the same selected original inside slot; when
unmarked, the original whole inner row is untouched. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
variable {I : Type}
set_option maxHeartbeats 1650000

def cfOriginalS2InnerOnFin31 (d : Vertex b m → ℤ) (j : Fin (F.aerials.card+F.grounds.card)) : ℤ :=
  d ((cfOriginalS2ClusterFin31 F L) j).val

theorem cfOriginalS2InnerOnFin_prefix31 (d : Vertex b m → ℤ)
    (j : Fin (F.aerials.card+F.grounds.card)) :
    (((cfOriginalS2ClusterVertexOrder31 F L).take j.val).map d).sum =
      cfActualFinPrefixDegree31 (cfOriginalS2InnerOnFin31 F L d) j := by
  rw [cfActualFinPrefixDegree_take31,List.map_take,cfOriginalS2ClusterVertexOrder31,List.map_ofFn]
  rfl

theorem cfOriginalS2InnerOnFin_hit31 (a : Arc b m) (r : Option I) (d : Vertex b m → ℤ)
    (j : Fin (F.aerials.card+F.grounds.card)) (h : a.2=((cfOriginalS2ClusterFin31 F L) j).val) :
    cfOriginalS2InnerOnFin31 F L (cfActualArcBody31 a r d) =
      cfActualRefillIndexBody31 (cfOriginalS2InnerOnFin31 F L d) r j := by
  funext i
  let E := cfOriginalS2ClusterFin31 F L
  have he : a.2=(E i).val ↔ i=j := by
    constructor
    · intro z
      exact E.injective (Subtype.ext (z.symm.trans h))
    · intro z
      exact h.trans (congrArg (fun j => (E j).val) z.symm)
  simp only [cfOriginalS2InnerOnFin31,cfActualArcBody31,cfActualRefillIndexBody31]
  by_cases e : i=j
  · rw [if_pos e,if_pos (he.mpr e)]
  · rw [if_neg e,if_neg (fun z => e (he.mp z))]

theorem cfOriginalS2InnerOnFin_miss31 (a : Arc b m) (r : Option I) (d : Vertex b m → ℤ)
    (h : ¬ inside F.aerials F.grounds a.2) :
    cfOriginalS2InnerOnFin31 F L (cfActualArcBody31 a r d) = cfOriginalS2InnerOnFin31 F L d := by
  funext i
  have e : a.2 ≠ ((cfOriginalS2ClusterFin31 F L) i).val :=
    fun z => h (z.symm ▸ ((cfOriginalS2ClusterFin31 F L) i).property)
  simp only [cfOriginalS2InnerOnFin31,cfActualArcBody31,if_neg e,sub_zero]

#print axioms cfOriginalS2InnerOnFin_prefix31
#print axioms cfOriginalS2InnerOnFin_hit31
#print axioms cfOriginalS2InnerOnFin_miss31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
