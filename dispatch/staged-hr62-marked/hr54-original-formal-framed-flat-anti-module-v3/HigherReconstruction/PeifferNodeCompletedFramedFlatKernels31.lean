import HigherReconstruction.PeifferNodeFramedPolynomialGlueExact31
import HigherReconstruction.PeifferNodeCechFormal

/-! The two complete original kernels after untwisting the right frame.
Use the very same baseEval/lineEval, pushforward and the adic flatness
instance from the original completion. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private theorem nodeFrameIdentifies31
    {D R L N U V W : Type u} [CommRing D] [CommRing R]
    [AddCommGroup L] [Module D L] [AddCommGroup N] [Module R N]
    [AddCommGroup U] [Module D U] [AddCommGroup V] [Module D V]
    [AddCommGroup W] [Module D W]
    (p : D →+* R) (f : L →ₛₗ[p] N) (i : L →ₗ[D] V)
    (d : V →ₗ[D] W) (e : U ≃ₗ[D] V)
    (hp : Change.Identified p f) (hi : Function.Injective i)
    (hx : Function.Exact (e.symm.toLinearMap.comp i) (d.comp e.toLinearMap))
    (hf : letI : Algebra D R := p.toAlgebra; Module.Flat D R) :
    Change.Identifies (L := L) (N := N) (V := U) (W := W) p f
      (e.symm.toLinearMap.comp i) (d.comp e.toLinearMap) :=
  Change.identifies p f _ _ hp (e.symm.injective.comp hi) hx hf

private def nodeReflectionAntiModule31 {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (r : Reflection k S) : Module r.base r.anti := Submodule.module r.anti

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- Fixed sections with the literal original baseEval and the
unchanged completed base, in the j=0 untwisted chart frame. -/
def literalCompletedNodeFramedSections0Flat31 :=
  @nodeFrameIdentifies31 ↥(cone k) ↥((reflection k).base) ↥(cone k) ↥((reflection k).base)
    (Pair k 0) (Pair k 0) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup ↥(cone k))) (inferInstanceAs (Module ↥(cone k) ↥(cone k)))
    (inferInstanceAs (AddCommGroup ↥((reflection k).base)))
    (inferInstanceAs (Module ↥((reflection k).base) ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (baseEval (reflection k) (formalS k)).toRingHom
    (baseEval (reflection k) (formalS k)).toRingHom.toSemilinearMap
    (glue0 k) (delta k 0) (literalNodeChartFrames31 k 0)
    (pushforward (k := k)).1 (glue0_inj k) (literalNodeFramedGlue0Exact31 k) (flat (k := k))

/-- Anti-fixed sections with the literal original lineEval in the
j=1 untwisted chart frame, using the same completion scalar. -/
def literalCompletedNodeFramedSections1Flat31 :=
  @nodeFrameIdentifies31 ↥(cone k) ↥((reflection k).base) ↥(line k) ↥((reflection k).anti)
    (Pair k 0) (Pair k 1) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup ↥(line k))) (inferInstanceAs (Module ↥(cone k) ↥(line k)))
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti)))
    (nodeReflectionAntiModule31 (reflection k))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup (Pair k 1))) (inferInstanceAs (Module ↥(cone k) (Pair k 1)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (baseEval (reflection k) (formalS k)).toRingHom
    (lineEval (reflection k) (formalS k))
    (glue1 k) (delta k 1) (literalNodeChartFrames31 k 1)
    (pushforward (k := k)).2.1 (glue1_inj k) (literalNodeFramedGlue1Exact31 k) (flat (k := k))

#print axioms literalCompletedNodeFramedSections0Flat31
#print axioms literalCompletedNodeFramedSections1Flat31
end HigherReconstruction.ResidueDual.Node.Cech
end
