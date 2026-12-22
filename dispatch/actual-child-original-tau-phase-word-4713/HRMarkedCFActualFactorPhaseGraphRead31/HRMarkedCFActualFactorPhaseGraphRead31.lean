import HigherReconstruction.HRMarkedCFOriginalS2InnerOperatorPhase31

/-! The child factor crossing phase is precisely the existing actual
top-graph τ phase on a graph factor. The ground factor has empty
edge word; it does not postulate a graph or a phase. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {I : Type}

theorem cfActualFactorRank_address31 {b m : ℕ} :
    (cfActualFactorRank31 : Vertex b m → ℕ) = address := by
  funext v
  cases v <;> rfl

theorem cfActualFactorTotal_matrix31 {b m : ℕ} (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    cfActualFactorTotalDegree31 s d = total s d := by
  funext v
  cases v <;> rfl

theorem cfActualFactorBody_matrix31 {b m : ℕ} (e : Arc b m) (r : Option I) (d : Vertex b m → ℤ) :
    cfActualRankDebit31 d e.2 (axisDegree r) = cfActualArcBody31 e r d := by
  funext v
  by_cases he : v=e.2
  · have h := he.symm
    simp only [cfActualRankDebit31,cfActualArcBody31,if_pos he,if_pos h]
  · have h := Ne.symm he
    simp only [cfActualRankDebit31,cfActualArcBody31,if_neg he,if_neg h]

theorem cfActualFactorArcPhase_graph31 {b m : ℕ} (e : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    cfActualFactorArcPhase31 e r s d = cfActualArcCrossSign31 e r s d := by
  rw [← cfActualArcRankCross_default31]
  simp only [cfActualFactorArcPhase31,cfActualArcRankCrossSign31,cfActualFactorRank_address31,
    cfActualFactorTotal_matrix31,cfActualFactorBody_matrix31]

variable [DecidableEq I]

def cfActualFactorPhaseWord31 {a n : ℕ} (T : Factor a n) (c : T.Axis → Option I)
    (s : Fin a × Option I → ℕ) (d : Fin a ⊕ Fin n → ℤ) : List T.Axis → ℤ
  | [] => 0
  | i::l =>
      let e := T.edge i
      let r := c i
      cfActualFactorArcPhase31 e r s d +
        cfActualFactorPhaseWord31 T c (remaining s (e.1,r))
          (cfActualRankDebit31 d e.2 (axisDegree r)) l

theorem cfActualFactorPhaseWord_graph31 {b m : ℕ} (G : Graph b m) (c : Colour b m I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (l : List (Slot b m)) :
    cfActualFactorPhaseWord31 (Factor.graph G) c s d l =
      cfActualArcWordExponent31 s d (l.map (fun i => ((G.src i,G.dst i),c i))) := by
  induction l generalizing s d with
  | nil => rfl
  | cons i l ih =>
    simp only [cfActualFactorPhaseWord31,List.map_cons,cfActualArcWordExponent31]
    have h : (Factor.graph G).edge i = (G.src i,G.dst i) := rfl
    rw [h,cfActualFactorArcPhase_graph31,cfActualFactorBody_matrix31,ih]

theorem cfActualFactorPhaseWord_ground31 (c : Factor.ground.Axis → Option I)
    (s : Fin 0 × Option I → ℕ) (d : Fin 0 ⊕ Fin 2 → ℤ) :
    cfActualFactorPhaseWord31 Factor.ground c s d (cfActualFactorSlots31 Factor.ground) = 0 := rfl

#print axioms cfActualFactorArcPhase_graph31
#print axioms cfActualFactorPhaseWord_graph31
#print axioms cfActualFactorPhaseWord_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
