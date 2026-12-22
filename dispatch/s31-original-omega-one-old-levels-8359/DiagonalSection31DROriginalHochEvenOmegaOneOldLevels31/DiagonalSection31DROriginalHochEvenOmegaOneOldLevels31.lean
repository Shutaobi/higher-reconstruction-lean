import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneAllRowsMC31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneNativeEndpointsIff31

/-! The proof that the original target wire pair satisfies the *old*
four completed interval equations iff its same installed Ω₁ simplex is
MC with the two original faces, t₀=0 at vertex 1 and t₀=1 at vertex 0. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (ev)
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenOmegaOne_oldLevel_iff31 (P : Palette k I) (W : ℕ)
    (u v : DR.Vert P .even (W:ℤ)) (z : NativeHochEvenOmegaOneWires31 P W) (m : ℕ) :
    DR.Hochschild.level u v m (z.1.val m) (z.2.val m) ↔
      (ev (0:k) (z.1.val m) = IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) ∧
        ev (1:k) (z.1.val m) = IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial v)) ∧
      (nativeHochEvenOmegaOne_curvatureRow31 P W z m ∧
        nativeHochEvenOmegaOne_evolutionRow31 P W z m) :=
  ⟨fun h => ⟨⟨h.start, h.finish⟩, ⟨h.curvature, h.evolution⟩⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

theorem nativeHochEvenOmegaOne_oldLevels_iff31 (P : Palette k I) (W : ℕ)
    (u v : DR.Vert P .even (W:ℤ)) (z : NativeHochEvenOmegaOneWires31 P W) :
    let A := hochOps P W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (∀ m, DR.Hochschild.level u v m (z.1.val m) (z.2.val m)) ↔
      A.MC X ∧
        (A.restrict (fun _ : Fin 1 => (1 : Fin 2)) X = (nativeHochEvenPointEquiv31 P W u).val ∧
         A.restrict (fun _ : Fin 1 => (0 : Fin 2)) X = (nativeHochEvenPointEquiv31 P W v).val) := by
  intro A X
  have hc := nativeHochEvenOmegaOne_mc_iff_oldRows31 P W z
  have hf := nativeHochEvenOmegaOne_endpoints_iff31 z u v
  constructor
  · intro h
    exact ⟨hc.mpr (fun m => ((nativeHochEvenOmegaOne_oldLevel_iff31 P W u v z m).mp (h m)).2),
      hf.mpr (fun m => ((nativeHochEvenOmegaOne_oldLevel_iff31 P W u v z m).mp (h m)).1)⟩
  · intro h m
    exact (nativeHochEvenOmegaOne_oldLevel_iff31 P W u v z m).mpr ⟨hf.mp h.2 m, hc.mp h.1 m⟩

#print axioms nativeHochEvenOmegaOne_oldLevel_iff31
#print axioms nativeHochEvenOmegaOne_oldLevels_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
