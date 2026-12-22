import HigherReconstruction.PeifferNodeCompletedFramedFlatKernels31
import HigherReconstruction.PeifferNodeCompletedCechWholeDiff31

/-! Move actual original flat kernels to the original completed chart
coordinates. The equivalence reads the same baseEval/lineEval
generators through the very same comparison, not another kernel. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private def nodeChartKernelEquiv31 {R X Y W : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup W] [Module R W]
    (e : X ≃ₗ[R] Y) (a : X →ₗ[R] W) (b : Y →ₗ[R] W)
    (h : b.comp e.toLinearMap = a) : (LinearMap.ker a) ≃ₗ[R] (LinearMap.ker b) where
  toFun x := ⟨e x.val, by
    change b (e x.val) = 0
    exact (DFunLike.congr_fun h x.val).trans x.property⟩
  invFun y := ⟨e.symm y.val, by
    change a (e.symm y.val) = 0
    have h' : b (e (e.symm y.val)) = a (e.symm y.val) := DFunLike.congr_fun h (e.symm y.val)
    rw [e.apply_symm_apply] at h'
    exact h'.symm.trans y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' r x := Subtype.ext (e.map_smul r x.val)

private theorem nodeActualChartKernelOfFramed31
    {D R L N V A C W : Type u} [CommRing D] [CommRing R]
    [AddCommGroup L] [Module D L] [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module D V] [AddCommGroup A] [Module D A]
    [AddCommGroup C] [Module D C] [AddCommGroup W] [Module D W]
    (p : D →+* R) (f : L →ₛₗ[p] N) (g : L →ₗ[D] V) (d : V →ₗ[D] W)
    (old : Change.Identifies (L := L) (N := N) (V := V) (W := W) p f g d) :
    letI : Algebra D R := p.toAlgebra
    ∀ (e : (R ⊗[D] V) ≃ₗ[R] ((R ⊗[D] A) × (R ⊗[D] C)))
      (b : ((R ⊗[D] A) × (R ⊗[D] C)) →ₗ[R] (R ⊗[D] W)),
      b.comp e.toLinearMap = d.baseChange R →
      ∃ E : N ≃ₗ[R] LinearMap.ker b,
        ∀ (a : R) (l : L), (E (a • f l)).val = e (a ⊗ₜ[D] g l) := by
  letI : Algebra D R := p.toAlgebra
  intro e b h
  obtain ⟨s, hs⟩ := old
  refine ⟨s.trans (nodeChartKernelEquiv31 e (d.baseChange R) b h), ?_⟩
  intro a l
  change e ((s (a • f l)).val) = e (a ⊗ₜ[D] g l)
  rw [hs a l]

private def nodeActualChartReflectionAntiModule31 {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (r : Reflection k S) : Module r.base r.anti := Submodule.module r.anti

variable (k : Type u) [Field k] [NeZero (2 : k)]
attribute [local instance] literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

/-- Exact kernel on the two actual completed charts in degree j=0,
via the same baseEval and with its scalar-generated tensor formula. -/
def literalCompletedNodeActualChartKernel0Flat31 :=
  @nodeActualChartKernelOfFramed31 ↥(cone k) ↥((reflection k).base) ↥(cone k) ↥((reflection k).base)
    (Pair k 0) ↥(chartU k) ↥(chartW k) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup ↥(cone k))) (inferInstanceAs (Module ↥(cone k) ↥(cone k)))
    (inferInstanceAs (AddCommGroup ↥((reflection k).base)))
    (inferInstanceAs (Module ↥((reflection k).base) ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (baseEval (reflection k) (formalS k)).toRingHom
    (baseEval (reflection k) (formalS k)).toRingHom.toSemilinearMap
    (literalNodeFramedGlue0_31 k) (literalNodeFramedDelta31 k 0)
    (literalCompletedNodeFramedSections0Flat31 k)
    (literalCompletedNodeUntwistedChartPair31 k) (literalCompletedNodeChartDifferenceLinear31 k 0)
    (literalCompletedNodeChartWholeDifference31 k 0)

/-- Exact kernel on the same two actual completed charts in degree
j=1, via the original anti-fixed lineEval and the positive frame. -/
def literalCompletedNodeActualChartKernel1Flat31 :=
  @nodeActualChartKernelOfFramed31 ↥(cone k) ↥((reflection k).base) ↥(line k) ↥((reflection k).anti)
    (Pair k 0) ↥(chartU k) ↥(chartW k) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup ↥(line k))) (inferInstanceAs (Module ↥(cone k) ↥(line k)))
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti)))
    (nodeActualChartReflectionAntiModule31 (reflection k))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (baseEval (reflection k) (formalS k)).toRingHom
    (lineEval (reflection k) (formalS k))
    (literalNodeFramedGlue1_31 k) (literalNodeFramedDelta31 k 1)
    (literalCompletedNodeFramedSections1Flat31 k)
    (literalCompletedNodeUntwistedChartPair31 k) (literalCompletedNodeChartDifferenceLinear31 k 1)
    (literalCompletedNodeChartWholeDifference31 k 1)

#print axioms literalCompletedNodeActualChartKernel0Flat31
#print axioms literalCompletedNodeActualChartKernel1Flat31
end HigherReconstruction.ResidueDual.Node.Cech
end
