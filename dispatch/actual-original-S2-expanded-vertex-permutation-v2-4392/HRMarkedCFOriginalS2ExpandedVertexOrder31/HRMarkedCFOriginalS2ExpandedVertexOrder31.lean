import HigherReconstruction.HRMarkedCFOriginalS2VertexPartition31
import HigherReconstruction.HRMarkedCFActualFactorVertices31

/-! Substituting the real marked ground by the ordered inside block
uses every literal parent vertex exactly once. The expanded order is
kept distinct from the original aerial-then-ground parent order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1350000

def cfOriginalS2ClusterVertexOrder31 : List (Vertex b m) :=
  List.ofFn (fun i => ((cfOriginalS2ClusterFin31 F L) i).val)

theorem cfOriginalS2ClusterVertexOrder_mem31 (v : Vertex b m) :
    v ∈ cfOriginalS2ClusterVertexOrder31 F L ↔ inside F.aerials F.grounds v := by
  rw [cfOriginalS2ClusterVertexOrder31,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ((cfOriginalS2ClusterFin31 F L) i).property
  · intro hv
    obtain ⟨i,hi⟩ := (cfOriginalS2ClusterFin31 F L).surjective ⟨v,hv⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem cfOriginalS2ClusterVertexOrder_nodup31 :
    (cfOriginalS2ClusterVertexOrder31 F L).Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => (cfOriginalS2ClusterFin31 F L).injective (Subtype.ext h))

def cfOriginalS2ExpandedVertexBlock31 (v : CFOriginalS2OuterVertex31 F) :
    List (Vertex b m) :=
  match (cfOriginalS2OuterVertexEquiv31 F L) v with
  | none => cfOriginalS2ClusterVertexOrder31 F L
  | some y => [y.val]

theorem cfOriginalS2ExpandedVertexBlock_nodup31 (v : CFOriginalS2OuterVertex31 F) :
    (cfOriginalS2ExpandedVertexBlock31 F L v).Nodup := by
  cases h : (cfOriginalS2OuterVertexEquiv31 F L) v with
  | none => simpa only [cfOriginalS2ExpandedVertexBlock31,h] using
      cfOriginalS2ClusterVertexOrder_nodup31 F L
  | some a => simp [cfOriginalS2ExpandedVertexBlock31,h]

theorem cfOriginalS2ExpandedVertexBlock_disjoint31 (v w : CFOriginalS2OuterVertex31 F)
    (a : Vertex b m)
    (hv : a ∈ cfOriginalS2ExpandedVertexBlock31 F L v)
    (hw : a ∈ cfOriginalS2ExpandedVertexBlock31 F L w) : v=w := by
  let E := cfOriginalS2OuterVertexEquiv31 F L
  apply E.injective
  cases ev : E v with
  | none =>
    have ev' : (cfOriginalS2OuterVertexEquiv31 F L) v = none := ev
    have hvin : inside F.aerials F.grounds a :=
      (cfOriginalS2ClusterVertexOrder_mem31 F L a).mp
        (by simpa only [cfOriginalS2ExpandedVertexBlock31,ev'] using hv)
    cases ew : E w with
    | none => rfl
    | some u =>
      have ew' : (cfOriginalS2OuterVertexEquiv31 F L) w = some u := ew
      have ha : a=u.val := by simpa [cfOriginalS2ExpandedVertexBlock31,ew'] using hw
      exact (u.property (ha ▸ hvin)).elim
  | some u =>
    have ev' : (cfOriginalS2OuterVertexEquiv31 F L) v = some u := ev
    have ha : a=u.val := by simpa [cfOriginalS2ExpandedVertexBlock31,ev'] using hv
    cases ew : E w with
    | none =>
      have ew' : (cfOriginalS2OuterVertexEquiv31 F L) w = none := ew
      have hwin : inside F.aerials F.grounds a :=
        (cfOriginalS2ClusterVertexOrder_mem31 F L a).mp
          (by simpa only [cfOriginalS2ExpandedVertexBlock31,ew'] using hw)
      exact (u.property (ha ▸ hwin)).elim
    | some z =>
      have ew' : (cfOriginalS2OuterVertexEquiv31 F L) w = some z := ew
      have hb : a=z.val := by simpa [cfOriginalS2ExpandedVertexBlock31,ew'] using hw
      exact congrArg some (Subtype.ext (ha.symm.trans hb))

def cfOriginalS2ExpandedVertexOrder31 : List (Vertex b m) :=
  (cfActualFactorVertices31 (b+1-F.aerials.card) (m-F.grounds.card+1)).flatMap
    (cfOriginalS2ExpandedVertexBlock31 F L)

theorem cfOriginalS2ExpandedVertexOrder_nodup31 :
    (cfOriginalS2ExpandedVertexOrder31 F L).Nodup := by
  rw [cfOriginalS2ExpandedVertexOrder31,List.nodup_flatMap]
  refine ⟨fun v _ => cfOriginalS2ExpandedVertexBlock_nodup31 F L v,
    (cfActualFactorVertices_nodup31 _ _).imp ?_⟩
  intro v w h a hv hw
  exact h (cfOriginalS2ExpandedVertexBlock_disjoint31 F L v w a hv hw)

theorem cfOriginalS2ExpandedVertexOrder_mem31 (a : Vertex b m) :
    a ∈ cfOriginalS2ExpandedVertexOrder31 F L := by
  let E := cfOriginalS2OuterVertexEquiv31 F L
  by_cases h : inside F.aerials F.grounds a
  · refine List.mem_flatMap.mpr ⟨E.symm none,cfActualFactorVertices_mem31 _,?_⟩
    rw [cfOriginalS2ExpandedVertexBlock31,show (cfOriginalS2OuterVertexEquiv31 F L) (E.symm none) = none
      from E.apply_symm_apply none]
    exact (cfOriginalS2ClusterVertexOrder_mem31 F L a).mpr h
  · let u : CFOriginalS2OutsideVertex31 F := ⟨a,h⟩
    refine List.mem_flatMap.mpr ⟨E.symm (some u),cfActualFactorVertices_mem31 _,?_⟩
    rw [cfOriginalS2ExpandedVertexBlock31,show (cfOriginalS2OuterVertexEquiv31 F L) (E.symm (some u)) = some u
      from E.apply_symm_apply (some u)]
    exact List.mem_cons_self

theorem cfOriginalS2ExpandedVertexOrder_perm31 :
    (cfOriginalS2ExpandedVertexOrder31 F L).Perm (vertices b m) :=
  (List.perm_ext_iff_of_nodup (cfOriginalS2ExpandedVertexOrder_nodup31 F L) vertices_unique).mpr
    (fun v => ⟨fun _ => cfActualFactorVertices_mem31 v,fun _ => cfOriginalS2ExpandedVertexOrder_mem31 F L v⟩)

#print axioms cfOriginalS2ExpandedVertexBlock_disjoint31
#print axioms cfOriginalS2ExpandedVertexOrder_nodup31
#print axioms cfOriginalS2ExpandedVertexOrder_mem31
#print axioms cfOriginalS2ExpandedVertexOrder_perm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
