import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneAllRowsMC31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneNativeEndpointsIff31

/-! The frozen source interval equations, read at every original cut, are exactly the native Ω₁ Maurer–Cartan condition and its two original vertex restrictions. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (ev)
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_oldLevel_iff31 (o : Weight.Labels I) (W : ℕ)
    (u v : Left o W k) (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0)
    (m : ℕ) :
    DR.Vectors.level u v m (z.1.val m) (z.2.val m) ↔
      (ev (0:k) (z.1.val m) = Weight.window k I W 1 m (DR.Vectors.initial u) ∧
        ev (1:k) (z.1.val m) = Weight.window k I W 1 m (DR.Vectors.initial v)) ∧
      (nativePolyOmegaOne_oldCurvatureRow31 o W z m ∧
        nativePolyOmegaOne_oldEvolutionRow31 o W z m) :=
  ⟨fun h => ⟨⟨h.start, h.finish⟩,
      ⟨nativePolyOmegaOne_oldCurvatureRow31_of_level o W u v z m h,
       nativePolyOmegaOne_oldEvolutionRow31_of_level o W u v z m h⟩⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

theorem nativePolyOmegaOne_oldLevels_iff31 (o : Weight.Labels I) (W : ℕ)
    (u v : Left o W k) (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (∀ m, DR.Vectors.level u v m (z.1.val m) (z.2.val m)) ↔
      A.MC X ∧
        (A.restrict (fun _ : Fin 1 => (1 : Fin 2)) X = (nativePolyPointEquiv31 o W u).val ∧
         A.restrict (fun _ : Fin 1 => (0 : Fin 2)) X = (nativePolyPointEquiv31 o W v).val) := by
  intro A X
  have hc := nativePolyOmegaOne_mc_iff_oldRows31 o W z
  have hf := nativePolyOmegaOne_endpoints_iff31 z u v
  constructor
  · intro h
    exact ⟨hc.mpr (fun m => ((nativePolyOmegaOne_oldLevel_iff31 o W u v z m).mp (h m)).2),
      hf.mpr (fun m => ((nativePolyOmegaOne_oldLevel_iff31 o W u v z m).mp (h m)).1)⟩
  · intro h m
    exact (nativePolyOmegaOne_oldLevel_iff31 o W u v z m).mpr ⟨hf.mp h.2 m, hc.mp h.1 m⟩

#print axioms nativePolyOmegaOne_oldLevel_iff31
#print axioms nativePolyOmegaOne_oldLevels_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
