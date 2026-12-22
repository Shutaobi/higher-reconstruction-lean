import HigherReconstruction.HRFormsLineArc
import HigherReconstruction.HRFormsAgreement

/- HRFormsLineActual | source 479a2c3b56893ca43bc9edee3c92bc215c5a319a09cddef606abaf93d336ced5
The same completed Schouten and even Hochschild path spaces map bijectively to the actual arcs of their Ωₙ loci. Uses the two previously selected vertex identifications and the full shifted signs. Not a source-target equivalence.
The target Ω₁ identification simultaneously covers fixed and odd via the same level equation; its even specialization reduces unchanged. -/

/-! Exact Ω₁ equations on the same positive filtered Schouten and
even Hochschild brackets, with their already selected point charts. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ} {o : Weight.Labels I}
set_option maxHeartbeats 710000
set_option synthInstance.maxHeartbeats 120000

open HigherReconstruction.OddRoof.CompletedInterval (Equations)

theorem srcCoeff (u : Left o W k) (m : ℕ) :
    (polyOps k o W).coeffAt (srcPoints o u).val m =
      Weight.window k I W 1 m (DR.Vectors.initial u) := by
  have q : (polyOps k o W).axis (srcPoints o u).val =
      DR.Vectors.chart k I W (DR.Vectors.initial u) :=
    ((polyOps k o W).axis).apply_symm_apply _
  rw [Ops.coeffAt,q]
  exact DR.Vectors.chart_at (DR.Vectors.initial u) m

variable {j : Side} {M : ℤ}
theorem sideCoeff (u : DR.Vert P j M) (m : ℕ) :
    (Legs.ops P j M).coeffAt (sidePoints P j M u).val m =
      IntervalQuotient.cut P j M 1 m (DR.Hochschild.initial u) := by
  have q : (Legs.ops P j M).axis (sidePoints P j M u).val =
      DR.Hochschild.chart P j M (DR.Hochschild.initial u) :=
    ((Legs.ops P j M).axis).apply_symm_apply _
  rw [Ops.coeffAt,q]
  exact DR.Hochschild.chart_at (DR.Hochschild.initial u) m

theorem fitSource (u v : Left o W k) (z : (polyOps k o W).Wires) :
    (∀ m, DR.Vectors.level u v m (z.1.val m) (z.2.val m)) ↔
    (polyOps k o W).fits (srcPoints o u).val (srcPoints o v).val z := by
  apply forall_congr'
  intro m
  rw [srcCoeff,srcCoeff]
  change _ ↔ Equations (V:=Weight.Trunc k I W 1 m) (U:=Weight.Trunc k I W 0 m)
    (W:=Weight.Trunc k I W 2 m) 0 0 (Weight.χ k 0 • DR.Vectors.op o k W 1 0 m)
    (Weight.χ k 0 • DR.Vectors.op o k W 1 1 m)
    (Weight.window k I W 1 m (DR.Vectors.initial u))
    (Weight.window k I W 1 m (DR.Vectors.initial v)) (z.1.val m) (z.2.val m)
  rw [show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,one_smul]
  rfl

theorem fitSide (u v : DR.Vert P j M) (z : (Legs.ops P j M).Wires) :
    (∀ m, DR.Hochschild.level u v m (z.1.val m) (z.2.val m)) ↔
    (Legs.ops P j M).fits (sidePoints P j M u).val (sidePoints P j M v).val z := by
  apply forall_congr'
  intro m
  rw [sideCoeff,sideCoeff]
  change _ ↔ Equations (V:=Trunc P j M 1 m) (U:=Trunc P j M 0 m)
    (W:=Trunc P j M 2 m) (IntervalQuotient.d P j M 0 m)
    (IntervalQuotient.d P j M 1 m)
    (Weight.χ k 0 • IntervalQuotient.b P j M 1 0 m)
    (Weight.χ k 0 • IntervalQuotient.b P j M 1 1 m)
    (IntervalQuotient.cut P j M 1 m (DR.Hochschild.initial u))
    (IntervalQuotient.cut P j M 1 m (DR.Hochschild.initial v))
    (z.1.val m) (z.2.val m)
  rw [show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,one_smul]
  rfl

def srcArcs (u v : Left o W k) :
    DR.Vectors.Omega u v ≃ (polyMC k o W).Arc (srcPoints o u) (srcPoints o v) :=
  ((Equiv.refl (polyOps k o W).Wires).subtypeEquiv (fitSource u v)).trans
    (arcSeries (polyOps k o W) (shifted_op o W) (srcPoints o u) (srcPoints o v))

def sideArcs (u v : DR.Vert P j M) :
    DR.Hochschild.Omega u v ≃ (Legs.dom P j M).Arc (sidePoints P j M u) (sidePoints P j M v) :=
  ((Equiv.refl (Legs.ops P j M).Wires).subtypeEquiv (fitSide (j:=j) (M:=M) u v)).trans
    (arcSeries (Legs.ops P j M) (Legs.mixed P j M) (sidePoints P j M u) (sidePoints P j M v))

def tgtArcs (u v : DR.Vert P .even (W:ℤ)) :
    DR.Hochschild.Omega u v ≃ (hochMC P W).Arc (tgtPoints P (W:=W) u) (tgtPoints P (W:=W) v) :=
  sideArcs u v

#print axioms sideArcs
#print axioms srcCoeff
#print axioms sideCoeff
#print axioms fitSource
#print axioms fitSide
#print axioms srcArcs
#print axioms tgtArcs

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
