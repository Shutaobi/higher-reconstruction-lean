import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedDTransport21

/-! The degreewise coefficient equivalence has an additional
(-1)^r factor when viewed in original degree r=q+1 as a map to
the shift with differential -d. This is separate from the phase
of the literal A-prefix inside the coefficient equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedHom_shiftComparison21 (q : ℤ)
    (C₀ : NativeGraphMixedCoeffs21 F (q+1)) :
    twist ((q+1)+1) (nativeKellerMixedSignedHomEquiv21 F (q+1)
      ((nativeGraphEndpointMixedCochain21 F).d (q+1) C₀)) =
    -nativeKellerMixedIndependentD21 F q
      (twist (q+1) (nativeKellerMixedSignedHomEquiv21 F q C₀)) := by
  let Φ := nativeKellerMixedSignedHomEquiv21 F q
  let Ψ := nativeKellerMixedSignedHomEquiv21 F (q+1)
  let d : NativeGraphMixedCoeffs21 F (q+1) →ₗ[k] NativeGraphMixedCoeffs21 F ((q+1)+1) :=
    (nativeGraphEndpointMixedCochain21 F).d (q+1)
  let D := nativeKellerMixedIndependentD21 F q
  have h : Ψ (d C₀) = D (Φ C₀) := nativeKellerMixedIndependentD_transport21 F q C₀
  have hn : Ψ (d (-C₀)) = D (Φ (-C₀)) := nativeKellerMixedIndependentD_transport21 F q (-C₀)
  have hNeg : -(Ψ (d C₀)) = D (-(Φ C₀)) := by
    simpa only [map_neg] using hn
  change twist ((q+1)+1) (Ψ (d C₀)) = -D (twist (q+1) (Φ C₀))
  unfold twist
  by_cases hEven : (q+1)%2=0
  · have hOdd : ¬ ((q+1)+1)%2=0 := by omega
    simp only [if_neg hOdd,if_pos hEven]
    exact congrArg Neg.neg h
  · have hNext : ((q+1)+1)%2=0 := by omega
    simp only [if_pos hNext,if_neg hEven]
    exact (neg_neg _).symm.trans (congrArg Neg.neg hNeg)

#print axioms nativeKellerMixedSignedHom_shiftComparison21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
