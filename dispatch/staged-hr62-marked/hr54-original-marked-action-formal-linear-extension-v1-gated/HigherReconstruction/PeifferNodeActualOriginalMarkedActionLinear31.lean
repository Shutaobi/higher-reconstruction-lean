import HigherReconstruction.PeifferNodeActualOriginalMarkedActionProbes31

/-! Extend the exact finite original marked-action comparisons
to all inputs by formal-base linearity on the same original
fixed/anti pair and chart coordinates. No assertion about Γ. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

/-- The same row multiplication as the successful generator tests,
now as a linear map over the formal scalar base. -/
private def originalNodeMarkedMatrixLinear31 (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] (m : Matrix (Fin 2) (Fin 2) K) : (K × K) →ₗ[R] (K × K) :=
  ((LinearMap.mulLeft R (m 0 0)).comp (LinearMap.fst R K K) +
    (LinearMap.mulLeft R (m 0 1)).comp (LinearMap.snd R K K)).prod
  ((LinearMap.mulLeft R (m 1 0)).comp (LinearMap.fst R K K) +
    (LinearMap.mulLeft R (m 1 1)).comp (LinearMap.snd R K K))

private theorem originalNodeMarkedMatrixLinear_apply31 (R K : Type u)
    [CommRing R] [CommRing K] [Algebra R K] (m : Matrix (Fin 2) (Fin 2) K) (p : K × K) :
    originalNodeMarkedMatrixLinear31 R K m p = literalNodeMarkedMatrixApply31 m p := rfl

private theorem originalNodeMarkExtOfThree31 {R M Y : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup Y] [Module R Y]
    (A B : M) (generated : ∀ v : M, ∃ a b : R, a • A + b • B = v)
    (f g : (R × M) →ₗ[R] Y)
    (h0 : f (1,0) = g (1,0)) (hA : f (0,A) = g (0,A)) (hB : f (0,B) = g (0,B)) :
    f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,b,hx⟩ := generated x.2
  have he : x = x.1 • ((1 : R),(0 : M)) + a • ((0 : R),A) + b • ((0 : R),B) := by
    apply Prod.ext
    · change x.1 = x.1 * 1 + a * 0 + b * 0
      simp
    · change x.2 = x.1 • (0 : M) + a • A + b • B
      simpa only [smul_zero, zero_add] using hx.symm
  rw [he]
  simp only [map_add, map_smul, h0, hA, hB]

private theorem tensorNodeOriginalMarkLinearOfProbes31
    (D R U M : Type u) [CommRing D] [CommRing R] [CommRing U]
    [Algebra D R] [Algebra D U] [AddCommGroup M] [Module R M]
    (c : LiteralNodeActualChartCoordinates31 R M (R ⊗[D] U))
    (m : Matrix (Fin 2) (Fin 2) (R ⊗[D] U)) (op : (R × M) →ₗ[R] (R × M))
    (generated : ∀ v : M, ∃ a b : R, a • c.sourceA + b • c.sourceB = v)
    (test : ∀ z : LiteralNodeKernelGenerator31,
      literalNodeMarkedMatrixApply31 m (c.read (literalNodeOriginalKernelGeneratorPair31 c.sourceA c.sourceB z)) =
        c.read (op (literalNodeOriginalKernelGeneratorPair31 c.sourceA c.sourceB z))) :
    (originalNodeMarkedMatrixLinear31 R (R ⊗[D] U) m).comp c.read = c.read.comp op :=
  originalNodeMarkExtOfThree31 c.sourceA c.sourceB generated _ _
    (test .one) (test .a) (test .b)

private def nodeOriginalMarkedLinearAntiModule31 {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (r : Reflection k S) : Module r.base r.anti := Submodule.module r.anti

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- The checked original marked action on the whole fixed/anti
pair, after restriction into the literal completed U chart. -/
def literalCompletedNodeOriginalMarkedActionULinear31 (g : LiteralNodeOriginalMark31) :=
  @tensorNodeOriginalMarkLinearOfProbes31 ↥(cone k) ↥(Formal k) ↥(chartU k) ↥((reflection k).anti)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing ↥(chartU k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeUAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti))) (nodeOriginalMarkedLinearAntiModule31 (reflection k))
    (literalCompletedNodeOriginalChartCoordinatesU31 k) (literalNodeCompletedMarkU31 k g)
    (literalNodeOriginalMarkedOp31 k g) (Reflection.generators (reflection k))
    (literalCompletedNodeOriginalMarkedActionUOnGenerators31 k g)

/-- The same whole action and the same kernel coordinates before
projection, after restriction into the literal completed W chart. -/
def literalCompletedNodeOriginalMarkedActionWLinear31 (g : LiteralNodeOriginalMark31) :=
  @tensorNodeOriginalMarkLinearOfProbes31 ↥(cone k) ↥(Formal k) ↥(chartW k) ↥((reflection k).anti)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing ↥(chartW k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti))) (nodeOriginalMarkedLinearAntiModule31 (reflection k))
    (literalCompletedNodeOriginalChartCoordinatesW31 k) (literalNodeCompletedMarkW31 k g)
    (literalNodeOriginalMarkedOp31 k g) (Reflection.generators (reflection k))
    (literalCompletedNodeOriginalMarkedActionWOnGenerators31 k g)

#print axioms literalCompletedNodeOriginalMarkedActionULinear31
#print axioms literalCompletedNodeOriginalMarkedActionWLinear31
end HigherReconstruction.ResidueDual.Node.Cech
end
