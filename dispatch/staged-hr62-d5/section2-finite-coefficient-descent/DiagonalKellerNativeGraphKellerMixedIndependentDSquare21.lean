import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedDTransport21

/-! The actual independent differential squares to zero by two
applications of the same numbered coefficient comparison and
the square-zero operation of the old mixed subcomplex. Neither
a linear bundling of the independent operation nor a cochain
shift is needed for this check. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedIndependentD_square21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) :
    nativeKellerMixedIndependentD21 F (q+1) (nativeKellerMixedIndependentD21 F q C) = 0 := by
  let Φ := nativeKellerMixedSignedHomEquiv21 F q
  let Ψ := nativeKellerMixedSignedHomEquiv21 F (q+1)
  let Ω := nativeKellerMixedSignedHomEquiv21 F ((q+1)+1)
  let P := nativeGraphEndpointMixedCochain21 F
  obtain ⟨C₀, rfl⟩ := Φ.surjective C
  let C₁ : NativeGraphMixedCoeffs21 F ((q+1)+1) := P.d (q+1) C₀
  have h₀ : Ψ C₁ = nativeKellerMixedIndependentD21 F q (Φ C₀) :=
    nativeKellerMixedIndependentD_transport21 F q C₀
  have h₁ : Ω (P.d ((q+1)+1) C₁) = nativeKellerMixedIndependentD21 F (q+1) (Ψ C₁) :=
    nativeKellerMixedIndependentD_transport21 F (q+1) C₁
  have hz : P.d ((q+1)+1) C₁ = 0 := P.dd (q+1) C₀
  calc
    _ = nativeKellerMixedIndependentD21 F (q+1) (Ψ C₁) :=
      congrArg (nativeKellerMixedIndependentD21 F (q+1)) h₀.symm
    _ = Ω (P.d ((q+1)+1) C₁) := h₁.symm
    _ = Ω 0 := congrArg Ω hz
    _ = 0 := map_zero Ω

#print axioms nativeKellerMixedIndependentD_square21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
