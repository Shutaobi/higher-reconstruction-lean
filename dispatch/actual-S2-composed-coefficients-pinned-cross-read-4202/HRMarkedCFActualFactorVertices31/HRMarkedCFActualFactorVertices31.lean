import HigherReconstruction.HRMarkedCFActualCrossTargetRead31

/-! The actual CF vertex order is literally the Fin enumeration of the
aerial and then the ground factors. No permutation or sign is inserted
when using this enumeration to index a Leibniz target function. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

def cfActualFactorVertices31 (a m : ℕ) : List (Fin a ⊕ Fin m) :=
  ((List.finRange a).map Sum.inl) ++ ((List.finRange m).map Sum.inr)

theorem cfActualFactorVertices_index31 (a m : ℕ) :
    cfActualFactorVertices31 a m = List.ofFn (finSumFinEquiv (m:=a) (n:=m)).symm := by
  let E := finSumFinEquiv (m:=a) (n:=m)
  have hL : (fun i : Fin a => E.symm (i.castLE (Nat.le_add_right a m))) = Sum.inl := by
    funext i
    have hp : E (Sum.inl i) = i.castLE (Nat.le_add_right a m) :=
      finSumFinEquiv_apply_left i
    exact (congrArg E.symm hp.symm).trans (E.symm_apply_apply _)
  have hR : (fun i : Fin m => E.symm (i.natAdd a)) = Sum.inr := by
    funext i
    have hp : E (Sum.inr i) = i.natAdd a := finSumFinEquiv_apply_right i
    exact (congrArg E.symm hp.symm).trans (E.symm_apply_apply _)
  change cfActualFactorVertices31 a m = List.ofFn E.symm
  rw [List.ofFn_add,hL,hR]
  simp only [cfActualFactorVertices31,List.finRange,List.map_ofFn,Function.comp_def]

theorem cfActualFactorVertices_nodup31 (a m : ℕ) : (cfActualFactorVertices31 a m).Nodup := by
  rw [cfActualFactorVertices31,List.nodup_append]
  refine ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective,?_⟩
  intro v hv w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  exact fun e => by cases e

theorem cfActualFactorVertices_mem31 {a m : ℕ} (v : Fin a ⊕ Fin m) :
    v ∈ cfActualFactorVertices31 a m := by
  cases v <;> simp [cfActualFactorVertices31]

#print axioms cfActualFactorVertices_index31
#print axioms cfActualFactorVertices_nodup31
#print axioms cfActualFactorVertices_mem31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
