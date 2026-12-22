import HigherReconstruction.DiagonalSection31DROriginalOmegaOneNativeEndpointIff31

/-! Gather the two original endpoint conditions on the same Ω₁ wires.
This only changes the presentation of the two frozen face conditions;
it does not assume either curvature row or identify Arc yet. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (ev)
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {o : Weight.Labels I} {P : Palette k I} {W : ℕ}

theorem nativePolyOmegaOne_endpoints_iff31
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0)
    (u v : Left o W k) :
    let A := polyOps k o W
    let X := A.omegaWireCoords31 z
    (A.restrict (fun _ : Fin 1 => (1 : Fin 2)) X = (nativePolyPointEquiv31 o W u).val ∧
      A.restrict (fun _ : Fin 1 => (0 : Fin 2)) X = (nativePolyPointEquiv31 o W v).val) ↔
    ∀ m, ev (0:k) (z.1.val m) = Weight.window k I W 1 m (DR.Vectors.initial u) ∧
      ev (1:k) (z.1.val m) = Weight.window k I W 1 m (DR.Vectors.initial v) := by
  intro A X
  have h₀ := nativePolyOmegaOne_endpoint_iff31 z u (1 : Fin 2)
  have h₁ := nativePolyOmegaOne_endpoint_iff31 z v (0 : Fin 2)
  have e₀ : (1 : Fin 2) ≠ 0 := by decide
  have e₁ : (0 : Fin 2) = 0 := rfl
  constructor
  · rintro ⟨l,r⟩ m
    exact ⟨by simpa only [if_neg e₀] using (h₀.mp l m),
      by simpa only [if_pos e₁] using (h₁.mp r m)⟩
  · intro H
    exact ⟨h₀.mpr (fun m => by simpa only [if_neg e₀] using (H m).1),
      h₁.mpr (fun m => by simpa only [if_pos e₁] using (H m).2)⟩

theorem nativeHochEvenOmegaOne_endpoints_iff31
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (u v : DR.Vert P .even (W:ℤ)) :
    let A := hochOps P W
    let X := A.omegaWireCoords31 z
    (A.restrict (fun _ : Fin 1 => (1 : Fin 2)) X = (nativeHochEvenPointEquiv31 P W u).val ∧
      A.restrict (fun _ : Fin 1 => (0 : Fin 2)) X = (nativeHochEvenPointEquiv31 P W v).val) ↔
    ∀ m, ev (0:k) (z.1.val m) = IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) ∧
      ev (1:k) (z.1.val m) = IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial v) := by
  intro A X
  have h₀ := nativeHochEvenOmegaOne_endpoint_iff31 z u (1 : Fin 2)
  have h₁ := nativeHochEvenOmegaOne_endpoint_iff31 z v (0 : Fin 2)
  have e₀ : (1 : Fin 2) ≠ 0 := by decide
  have e₁ : (0 : Fin 2) = 0 := rfl
  constructor
  · rintro ⟨l,r⟩ m
    exact ⟨by simpa only [if_neg e₀] using (h₀.mp l m),
      by simpa only [if_pos e₁] using (h₁.mp r m)⟩
  · intro H
    exact ⟨h₀.mpr (fun m => by simpa only [if_neg e₀] using (H m).1),
      h₁.mpr (fun m => by simpa only [if_pos e₁] using (H m).2)⟩

#print axioms nativePolyOmegaOne_endpoints_iff31
#print axioms nativeHochEvenOmegaOne_endpoints_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
