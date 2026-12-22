import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldLevels31

/-! The source model on the original weighted sketch uses exactly the original polynomial Ω₀ vertices, Ω₁ wires and the ordered endpoint restrictions. This is a model for polyMC, not a Dolgushev–Rogers inverse. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def nativePolyOmegaOnePackArc31 (o : Weight.Labels I) (W : ℕ)
    (u v : Left o W k) :
    {X : (polyOps k o W).Zero 1 //
      (polyOps k o W).MC X ∧
        ((polyOps k o W).restrict (fun _ : Fin 1 => (1 : Fin 2)) X =
          (nativePolyPointEquiv31 o W u).val ∧
         (polyOps k o W).restrict (fun _ : Fin 1 => (0 : Fin 2)) X =
          (nativePolyPointEquiv31 o W v).val)} ≃
      (polyMC k o W).Arc (nativePolyPointEquiv31 o W u) (nativePolyPointEquiv31 o W v) where
  toFun x :=
    ⟨⟨x.val, x.property.1⟩, Subtype.ext x.property.2.1, Subtype.ext x.property.2.2⟩
  invFun y :=
    ⟨y.val.val, y.val.property,
      congrArg Subtype.val y.property.1, congrArg Subtype.val y.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

def nativePolyOmegaOneEquiv31 (o : Weight.Labels I) (W : ℕ)
    (u v : Left o W k) :
    DR.Vectors.Omega u v ≃
      (polyMC k o W).Arc (nativePolyPointEquiv31 o W u) (nativePolyPointEquiv31 o W v) := by
  let A := polyOps k o W
  let e : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0 ≃ A.Zero 1 :=
    A.omegaWireCoords31
  exact (e.subtypeEquiv (fun z => nativePolyOmegaOne_oldLevels_iff31 o W u v z)).trans
    (nativePolyOmegaOnePackArc31 o W u v)

theorem nativePolyOmegaOneEquiv_val31 (o : Weight.Labels I) (W : ℕ)
    (u v : Left o W k) (z : DR.Vectors.Omega u v) :
    (nativePolyOmegaOneEquiv31 o W u v z).val.val =
      (polyOps k o W).omegaWireCoords31 z.val := rfl

def nativePolyMCModel31 (o : Weight.Labels I) (W : ℕ) :
    DR.Simplicial.Model (DR.weighted k o W) (polyMC k o W) :=
  DR.Simplicial.vectors (X:=polyMC k o W) (nativePolyPointEquiv31 o W)
    (nativePolyOmegaOneEquiv31 o W)

#print axioms nativePolyOmegaOnePackArc31
#print axioms nativePolyOmegaOneEquiv31
#print axioms nativePolyOmegaOneEquiv_val31
#print axioms nativePolyMCModel31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
