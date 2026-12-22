import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrixProbes31
import HigherReconstruction.PeifferNodeActualOriginalMarkedChartCoordinates31

/-! The actual original four marked operators commute with the
literal U/W restriction coordinates on the three original kernel
generators. This is a finite action check, not scheme globalization. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

/-- The three original generators in the fixed/anti direct sum. -/
def literalNodeOriginalKernelGeneratorPair31 {R M : Type u} [CommRing R] [AddCommGroup M]
    (A B : M) : LiteralNodeKernelGenerator31 → R × M
  | .one => (1,0)
  | .a => (0,A)
  | .b => (0,B)

private theorem nodeOriginalChartReadNeg31 {R M K : Type u}
    [CommRing R] [AddCommGroup M] [Module R M] [Ring K] [Module R K]
    (c : LiteralNodeActualChartCoordinates31 R M K) (x : M) (a : K)
    (h : c.read (0,x) = (0,a)) : c.read (0,-x) = (0,-a) := by
  have hx : ((0 : R), -x) = -((0 : R), x) := Prod.ext neg_zero.symm rfl
  have ha : -((0 : K), a) = ((0 : K), -a) := Prod.ext neg_zero rfl
  rw [hx, map_neg, h, ha]

private theorem tensorNodeOriginalMarkedActionProbes31
    (D R U M : Type u) [CommRing D] [CommRing R] [CommRing U]
    [Algebra D R] [Algebra D U] [AddCommGroup M] [Module R M]
    (c : LiteralNodeActualChartCoordinates31 R M (R ⊗[D] U))
    (m : LiteralNodeOriginalMark31 → Matrix (Fin 2) (Fin 2) (R ⊗[D] U))
    (op : LiteralNodeOriginalMark31 → (R × M) → R × M) (u w v : R)
    (hdiag : ∀ x : R × M, op .e x = (x.1, 0) ∧ op .z x = (x.1, -x.2))
    (hAop : op .a (1,0) = (0,c.sourceA) ∧
      op .a (0,c.sourceA) = (u,0) ∧ op .a (0,c.sourceB) = (w,0))
    (hBop : op .b (1,0) = (0,c.sourceB) ∧
      op .b (0,c.sourceA) = (w,0) ∧ op .b (0,c.sourceB) = (v,0))
    (tested : ∀ mark gen,
      literalNodeMarkedMatrixApply31 (m mark) (literalNodeMarkedMatrixProbeVector31 c.coordA c.coordB gen) =
        literalNodeMarkedMatrixProbeOutput31 (c.scalar u) (c.scalar w) (c.scalar v)
          c.coordA c.coordB mark gen)
    (mark : LiteralNodeOriginalMark31) (gen : LiteralNodeKernelGenerator31) :
    literalNodeMarkedMatrixApply31 (m mark) (c.read (literalNodeOriginalKernelGeneratorPair31 c.sourceA c.sourceB gen)) =
      c.read (op mark (literalNodeOriginalKernelGeneratorPair31 c.sourceA c.sourceB gen)) := by
  have hScalar := c.readScalar
  have hScalarZero := c.scalarZero
  have hScalarOne := c.scalarOne
  have hA := c.readA
  have hB := c.readB
  have hNA := nodeOriginalChartReadNeg31 c c.sourceA c.coordA hA
  have hNB := nodeOriginalChartReadNeg31 c c.sourceB c.coordB hB
  have hE (x : R × M) := (hdiag x).1
  have hZ (x : R × M) := (hdiag x).2
  obtain ⟨hAone,hAA,hAB⟩ := hAop
  obtain ⟨hBone,hBA,hBB⟩ := hBop
  have hin : ∀ z,
      c.read (literalNodeOriginalKernelGeneratorPair31 c.sourceA c.sourceB z) =
        literalNodeMarkedMatrixProbeVector31 c.coordA c.coordB z := by
    intro z
    cases z with
    | one =>
      change c.read (1,0) = (1,0)
      rw [hScalar, hScalarOne]
    | a => exact hA
    | b => exact hB
  have hout : ∀ g z,
      c.read (op g (literalNodeOriginalKernelGeneratorPair31 c.sourceA c.sourceB z)) =
        literalNodeMarkedMatrixProbeOutput31 (c.scalar u) (c.scalar w) (c.scalar v)
          c.coordA c.coordB g z := by
    intro g z
    cases g <;> cases z <;> simp_all [literalNodeOriginalKernelGeneratorPair31,
      literalNodeMarkedMatrixProbeOutput31]
  rw [hin gen]
  exact (tested mark gen).trans (hout mark gen).symm

private def nodeOriginalMarkActionAntiModule31 {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (r : Reflection k S) : Module r.base r.anti := Submodule.module r.anti

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- Both sides are in the original U chart; choose the original
marked source operator and the already checked original U matrix. -/
def literalCompletedNodeOriginalMarkedActionUOnGenerators31 :=
  @tensorNodeOriginalMarkedActionProbes31 ↥(cone k) ↥(Formal k) ↥(chartU k) ↥((reflection k).anti)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing ↥(chartU k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeUAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti))) (nodeOriginalMarkActionAntiModule31 (reflection k))
    (literalCompletedNodeOriginalChartCoordinatesU31 k) (literalNodeCompletedMarkU31 k)
    (fun mark x => literalNodeOriginalMarkedOp31 k mark x)
    (reflection k).u (reflection k).w (reflection k).v
    (literalNodeOriginalDiagonalMarks31 k) (literalNodeOriginalAColumns31 k) (literalNodeOriginalBColumns31 k)
    (literalNodeCompletedMarkedMatrixUProbes31 k)

/-- The same original action in the original W chart; the selected
anti-kernel equivalence is the same as in U. -/
def literalCompletedNodeOriginalMarkedActionWOnGenerators31 :=
  @tensorNodeOriginalMarkedActionProbes31 ↥(cone k) ↥(Formal k) ↥(chartW k) ↥((reflection k).anti)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing ↥(chartW k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti))) (nodeOriginalMarkActionAntiModule31 (reflection k))
    (literalCompletedNodeOriginalChartCoordinatesW31 k) (literalNodeCompletedMarkW31 k)
    (fun mark x => literalNodeOriginalMarkedOp31 k mark x)
    (reflection k).u (reflection k).w (reflection k).v
    (literalNodeOriginalDiagonalMarks31 k) (literalNodeOriginalAColumns31 k) (literalNodeOriginalBColumns31 k)
    (literalNodeCompletedMarkedMatrixWProbes31 k)

#print axioms literalCompletedNodeOriginalMarkedActionUOnGenerators31
#print axioms literalCompletedNodeOriginalMarkedActionWOnGenerators31
end HigherReconstruction.ResidueDual.Node.Cech
end
