import HigherReconstruction.HRMarkedCFOriginalS2ExpandedVertexOrder31

/-! The rank is exactly the index in the true parent expanded order,
formed from the original ordered outer labels and the whole marked
inside block. There is no separate ordered model. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

def cfOriginalS2ExpandedVertexGet31 : Fin (cfOriginalS2ExpandedVertexOrder31 F L).length ≃ Vertex b m :=
  Equiv.ofBijective (cfOriginalS2ExpandedVertexOrder31 F L).get
    ⟨List.nodup_iff_injective_get.mp (cfOriginalS2ExpandedVertexOrder_nodup31 F L),
      fun v => List.mem_iff_get.mp (cfOriginalS2ExpandedVertexOrder_mem31 F L v)⟩

def cfOriginalS2ExpandedAddress31 (v : Vertex b m) : ℕ :=
  ((cfOriginalS2ExpandedVertexGet31 F L).symm v).val

theorem cfOriginalS2ExpandedAddress_inj31 : Function.Injective (cfOriginalS2ExpandedAddress31 F L) := by
  intro v w e
  apply (cfOriginalS2ExpandedVertexGet31 F L).symm.injective
  exact Fin.ext e

theorem cfOriginalS2ExpandedAddress_get31 (i : Fin (cfOriginalS2ExpandedVertexOrder31 F L).length) :
    cfOriginalS2ExpandedAddress31 F L ((cfOriginalS2ExpandedVertexOrder31 F L).get i) = i.val :=
  congrArg Fin.val ((cfOriginalS2ExpandedVertexGet31 F L).symm_apply_apply i)

theorem cfOriginalS2ExpandedAddress_sorted31 :
    (cfOriginalS2ExpandedVertexOrder31 F L).Pairwise
      (fun a b => cfOriginalS2ExpandedAddress31 F L a < cfOriginalS2ExpandedAddress31 F L b) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  change cfOriginalS2ExpandedAddress31 F L ((cfOriginalS2ExpandedVertexOrder31 F L).get ⟨i,hi⟩) <
    cfOriginalS2ExpandedAddress31 F L ((cfOriginalS2ExpandedVertexOrder31 F L).get ⟨j,hj⟩)
  rw [cfOriginalS2ExpandedAddress_get31,cfOriginalS2ExpandedAddress_get31]
  exact hij

theorem cfOriginalS2DefaultAddress_sorted31 :
    (vertices b m).Pairwise (fun a b => address a < address b) := by
  have he (v : Vertex b m) : address v = ((finSumFinEquiv (m:=b+1) (n:=m)) v).val := by
    cases v <;> rfl
  rw [show vertices b m = cfActualFactorVertices31 (b+1) m from rfl,cfActualFactorVertices_index31]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_ofFn,he,Equiv.apply_symm_apply]
  exact hij

#print axioms cfOriginalS2ExpandedAddress_inj31
#print axioms cfOriginalS2ExpandedAddress_get31
#print axioms cfOriginalS2ExpandedAddress_sorted31
#print axioms cfOriginalS2DefaultAddress_sorted31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
