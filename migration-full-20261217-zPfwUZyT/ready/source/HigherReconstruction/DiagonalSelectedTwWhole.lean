import HigherReconstruction.DiagonalSelectedTwFlexible
import HigherReconstruction.LPPair
/-! Reciprocal generation on the exact same COS unit. No assumption
of a target-side Tw functor, direct-sum coordinates, or probe ladder. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
open ActiveRows
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N)
    (forgetShift : O → O) (e t : O) (d : TwoGeneration k A N)

include P in
theorem actual_hulls (hc : M.dg.Pretriangulated) (layout : L.Chosen forgetShift e t)
    (diag : L.Diagram H d) (thick : d.Valid m g (fun _ => 0))
    (marks : SlotMarks L forgetShift H g u m)
    (tm : Mark L u t 0 d.t) (em : Mark L u e 1 d.e) :
    M.dg.Hull (Y.obj (objects e)) (Y.obj (objects t)) ∧
      M.dg.Hull (Y.obj (objects t)) (Y.obj (objects e)) := by
  have slots (a : Fin 4) (gen : O) (label : ∀ i ∈ L.active a, forgetShift (L.atSlot a i) = gen)
      (i : Fin N) (hi : i ∈ L.active a) :
      M.dg.GrSplit ((Y.obj ∘ objects ∘ L.atSlot a) i) (Y.obj (objects gen)) (L.shift (L.atSlot a i)) := by
    obtain ⟨r,sx,v,v'⟩ := marks a i hi
    rw [← label i hi]
    exact P.mark_split Y _ _ _ r sx v v'
  obtain ⟨R₂,R₃⟩ := P.pair Y L d diag thick tm em
  exact ⟨P.virtual_selected Y L 2 (d.twist 2) (P.tails L 2 d diag thick)
    hc e (slots 2 e layout.by_e) t R₂,
    P.virtual_selected Y L 3 (d.twist 3) (P.tails L 3 d diag thick)
    hc t (slots 3 t layout.by_t) e R₃⟩

#print axioms actual_hulls
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
