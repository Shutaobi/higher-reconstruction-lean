import HigherReconstruction.DiagonalDiagramShift
import HigherReconstruction.DiagonalWireTelescope
import HigherReconstruction.DiagonalConeSigned

/-! # The strict map into the Hom fiber is a quasi-isomorphism -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Diagram
variable (D : Diagram M)

variable (J : ModuleR Q)

theorem zero_on_source (n : ℤ) (x : (maps M J).X n) :
    (before D.difference J).app n ((before D.restrictSum J).app n x) = 0 := by
  apply graded_ext
  intro X q t e y
  rw [before_apply,before_apply,restrictSum_zero,map_zero]
  rfl

def intoMaps : Chain (tail (maps M J)) (fiber (before D.difference J)) :=
  intoFiber (before D.restrictSum J) (before D.difference J) (D.zero_on_source J)

theorem on_telescope (n : ℤ) (z : (maps M J).X (n+1)) :
    (reindex (before D.epsilon J)).app n z =
      ((Cells.glue D.difference J).comp (D.intoMaps J)).app n z := by
  apply graded_ext
  intro X q t e x
  change z.val X q t ⟨e⟩ (D.sumLeg X q x.1) =
    (Cells.join D.difference J n ((before D.restrictSum J).app (n+1) z,
      twist (n+1) (0 : (maps D.coproduct J).X n))).val X q t ⟨e⟩ x
  rw [Cells.join_eq]
  have hz : twist (n+1) (0 : (maps D.coproduct J).X n) = 0 := by simp [twist]
  dsimp only
  rw [hz]
  exact (add_zero _).symm

theorem epsilon_quasi (h : ∀ X, Nonempty (Witness D X)) : D.epsilon.QuasiIso := by
  intro X
  obtain ⟨w⟩ := h X
  exact w.telescope_quasi

theorem intoMaps_quasi (hj : KInjective J) (h : ∀ X, Nonempty (Witness D X)) :
    Quasi (D.intoMaps J) := by
  have hq := hj _ _ D.epsilon (D.epsilon_quasi h)
  have hr : Quasi (reindex (before D.epsilon J)) :=
    ⟨fun n => hq.lift (n+1),fun n => hq.detect (n+1)⟩
  exact (DiagonalTriangle.bij_quasi _ _ (Cells.glue_bij D.difference J)).cancel
    (hr.congr (D.on_telescope J))

#print axioms epsilon_quasi
#print axioms intoMaps_quasi
end Diagram
end
end HigherReconstruction.DiagonalEnriched
