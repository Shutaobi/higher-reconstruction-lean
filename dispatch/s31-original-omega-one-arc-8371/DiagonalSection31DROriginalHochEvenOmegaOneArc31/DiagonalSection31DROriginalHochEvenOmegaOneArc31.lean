import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneOldLevels31

/-! The native target one-simplex with both specified faces has the same
carrier as the original `DR.Hochschild.Omega`. This is an equivalence of
the actual Ω₁ path types, not an all-simplex or Kan inverse assertion. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open DR.Simplicial
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def nativeHochEvenOmegaOnePackArc31 (P : Palette k I) (W : ℕ)
    (u v : DR.Vert P .even (W:ℤ)) :
    {X : (hochOps P W).Zero 1 //
      (hochOps P W).MC X ∧
        ((hochOps P W).restrict (fun _ : Fin 1 => (1 : Fin 2)) X =
          (nativeHochEvenPointEquiv31 P W u).val ∧
         (hochOps P W).restrict (fun _ : Fin 1 => (0 : Fin 2)) X =
          (nativeHochEvenPointEquiv31 P W v).val)} ≃
      (hochMC P W).Arc (nativeHochEvenPointEquiv31 P W u) (nativeHochEvenPointEquiv31 P W v) where
  toFun x :=
    ⟨⟨x.val, x.property.1⟩, Subtype.ext x.property.2.1, Subtype.ext x.property.2.2⟩
  invFun y :=
    ⟨y.val.val, y.val.property,
      congrArg Subtype.val y.property.1, congrArg Subtype.val y.property.2⟩
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext (Subtype.ext rfl)

def nativeHochEvenOmegaOneEquiv31 (P : Palette k I) (W : ℕ)
    (u v : DR.Vert P .even (W:ℤ)) :
    DR.Hochschild.Omega u v ≃
      (hochMC P W).Arc (nativeHochEvenPointEquiv31 P W u) (nativeHochEvenPointEquiv31 P W v) := by
  let A := hochOps P W
  let e : NativeHochEvenOmegaOneWires31 P W ≃ A.Zero 1 := A.omegaWireCoords31
  exact (e.subtypeEquiv (fun z => nativeHochEvenOmegaOne_oldLevels_iff31 P W u v z)).trans
    (nativeHochEvenOmegaOnePackArc31 P W u v)

theorem nativeHochEvenOmegaOneEquiv_val31 (P : Palette k I) (W : ℕ)
    (u v : DR.Vert P .even (W:ℤ)) (z : DR.Hochschild.Omega u v) :
    (nativeHochEvenOmegaOneEquiv31 P W u v z).val.val =
      (hochOps P W).omegaWireCoords31 z.val := rfl

#print axioms nativeHochEvenOmegaOnePackArc31
#print axioms nativeHochEvenOmegaOneEquiv31
#print axioms nativeHochEvenOmegaOneEquiv_val31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
