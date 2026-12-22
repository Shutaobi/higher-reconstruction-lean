import D5ActualFreeEndTracePairing

/-! A restriction on the genuine free columns determines the
scalar restriction of their trace. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  {I : Type w} [Fintype I] [DecidableEq I]

theorem actualFreeEndMatrixEquiv_reads_col
    (g : Module.End A (I → A)) (i j : I) :
    actualFreeEndMatrixEquiv g i j = g (Pi.single j 1) i := by
  change LinearMap.toMatrixAlgEquiv (Pi.basisFun A I) g i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, Pi.basisFun_repr, Pi.basisFun_apply]

theorem actualFreeEndTrace_reads_scalars
    (r : A →+* B) (g : Module.End A (I → A)) (g' : Module.End B (I → B))
    (read : ∀ i j, r (g (Pi.single j 1) i) = g' (Pi.single j 1) i) :
    r (Matrix.trace (actualFreeEndMatrixEquiv g)) =
      Matrix.trace (actualFreeEndMatrixEquiv g') := by
  have h : (actualFreeEndMatrixEquiv g).map r = actualFreeEndMatrixEquiv g' := by
    apply Matrix.ext
    intro i j
    change r (actualFreeEndMatrixEquiv g i j) = actualFreeEndMatrixEquiv g' i j
    rw [actualFreeEndMatrixEquiv_reads_col, actualFreeEndMatrixEquiv_reads_col]
    exact read i j
  exact (AddMonoidHom.map_trace r (actualFreeEndMatrixEquiv g)).trans (congrArg Matrix.trace h)

#print axioms actualFreeEndMatrixEquiv_reads_col
#print axioms actualFreeEndTrace_reads_scalars
end HigherReconstruction.D5ActualAffine
end
