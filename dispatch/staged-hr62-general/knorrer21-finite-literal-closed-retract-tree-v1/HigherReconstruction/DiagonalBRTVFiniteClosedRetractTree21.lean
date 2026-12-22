import HigherReconstruction.DiagonalBRTVFiniteWitnessTreeMapRetracts21
import HigherReconstruction.DiagonalBRTVFiniteClassRetractTree21
import HigherReconstruction.DiagonalBRTVFiniteClosedGradedRetract21

/-! Refine a specified tree of graded retracts in an actual Table. Each
retract is replaced by two closed representatives and the native boundary
of degree minus one. The class readback recovers the entire given tree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at boundaries)
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

abbrev FiniteClosedRetractNode21 (X Y : S) :=
  Sigma fun n : ℤ => L.FiniteClosedGradedRetract21 X Y n

variable {X Y : S}

def finiteClosedRetractNode_toClass21 (q : L.FiniteClosedRetractNode21 X Y) :
    L.FiniteClassRetract21 X Y := by
  obtain ⟨n,t⟩ := q
  refine ⟨n,cls (L.hom X Y) n t.inc,cls (L.hom Y X) (-n) t.proj,?_⟩
  let unit : L.ZMap X X 0 := ⟨L.id X,L.closed X⟩
  have hbd : (L.zcomp (neg_add_cancel n) t.proj t.inc).val - unit.val ∈
      boundaries (L.hom X X) 0 :=
    (boundary_at (D:=L.hom X X) (n:=(-1:ℤ)) _).mpr ⟨t.homotopy,t.equation⟩
  exact (L.comp_cls (neg_add_cancel n) t.proj t.inc).trans ((cls_eq _ unit).mpr hbd)

theorem finiteClosedRetractNode_exists_sameClasses21 (r : L.FiniteClassRetract21 X Y) :
    ∃ q : L.FiniteClosedRetractNode21 X Y, L.finiteClosedRetractNode_toClass21 q = r := by
  obtain ⟨n,i,p,e⟩ := r
  obtain ⟨t,hi,hp⟩ := L.finiteClosedGradedRetract_ofClasses21 i p e
  refine ⟨⟨n,t⟩,?_⟩
  subst i
  subst p
  rfl

variable (endpoint : {X Y : S} → L.ZMap X Y 0 → S)

abbrev FiniteClosedClassTree21 (K Z : S) :=
  FiniteWitnessTree21 K (L.FiniteClosedRetractNode21) (fun X Y => L.ZMap X Y 0)
    (fun _ _ c => endpoint c) Z

def finiteClosedClassTree_toClassTree21 {K Z : S}
    (t : L.FiniteClosedClassTree21 endpoint K Z) : L.FiniteClassTree21 endpoint K Z :=
  FiniteWitnessTree21.mapRetracts21 (fun {_ _} q => L.finiteClosedRetractNode_toClass21 q) t

theorem finiteClosedClassTree_exists_sameClassTree21 {K Z : S}
    (t : L.FiniteClassTree21 endpoint K Z) :
    ∃ q : L.FiniteClosedClassTree21 endpoint K Z,
      L.finiteClosedClassTree_toClassTree21 endpoint q = t :=
  FiniteWitnessTree21.exists_mapRetracts21 (fun {_ _} q => L.finiteClosedRetractNode_toClass21 q)
    (fun {_ _} r => L.finiteClosedRetractNode_exists_sameClasses21 r) t

#print axioms finiteClosedRetractNode_toClass21
#print axioms finiteClosedRetractNode_exists_sameClasses21
#print axioms FiniteClosedClassTree21
#print axioms finiteClosedClassTree_toClassTree21
#print axioms finiteClosedClassTree_exists_sameClassTree21
end HigherReconstruction.PointRecovery.Morita.Table
end
