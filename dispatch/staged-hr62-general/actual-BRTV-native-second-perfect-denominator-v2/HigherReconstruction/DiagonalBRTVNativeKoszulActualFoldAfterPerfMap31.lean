import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldAfterPerf31

/-! Read the exact same arrow along the proved functor identifications.
Using heterogeneous equality prevents Lean from normalizing two
large but proved-equal localized endpoint labels before the proof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

theorem nativeKoszulActualFoldAfterPerf_map31 (a : Affine F)
    {A B : KoszulBounded31.derived31 F} (f : A ⟶ B) :
    HEq ((nativeKoszulActualFoldAfterPerf31 s a).map ((qKoszulPerf31 s).map f))
      ((actualKoszulCohsDerivedFoldOnK31 a).map f) :=
  Functor.hcongr_hom (nativeKoszulActualFoldAfterPerf_fac31 s a) f

theorem nativeRActualFoldAfterPerf_map31 (a : Affine F) {A B : BoundedCoh R} (f : A ⟶ B) :
    HEq ((nativeRActualFoldAfterPerf31 s a).map ((qPerf31 R).map ((qAc R).map f)))
      ((actualKoszulCohsDerivedFoldOnK31 a).map ((q31 F).map (nativeKoszulHom31 s f))) := by
  let H := nativeKoszulActualFoldAfterPerf31 s a
  let qf := (q31 F).map (nativeKoszulHom31 s f)
  have h := nativeKoszulAfterPerf_map31 s f
  have hm := congrArg (fun g => H.map g) h
  exact (heq_of_eq hm).trans (nativeKoszulActualFoldAfterPerf_map31 s a qf)

#print axioms nativeKoszulActualFoldAfterPerf_map31
#print axioms nativeRActualFoldAfterPerf_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
