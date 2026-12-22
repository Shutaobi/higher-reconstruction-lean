import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedIndependentDMatch21
import HigherReconstruction.DiagonalKellerNativeGraphEndpointMixedCochain21

/-! The numbered coefficient equivalence intertwines the original
mixed subcomplex and the independently computed mixed differential.
The old mixed block is projected from the differential of its
literal zero extension. This is the unsigned reindexing relation,
before any sign for a cochain shift. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedIndependentD_transport21 (q : ℤ)
    (C₀ : NativeGraphMixedCoeffs21 F (q+1)) :
    nativeKellerMixedSignedHomEquiv21 F (q+1)
      ((nativeGraphEndpointMixedCochain21 F).d (q+1) C₀) =
      nativeKellerMixedIndependentD21 F q (nativeKellerMixedSignedHomEquiv21 F q C₀) := by
  let P := NativeGraphLeftCoeffs21 F (q+1) ×
    (NativeGraphRightCoeffs21 F (q+1) × NativeGraphMixedCoeffs21 F (q+1))
  let A := nativeGraphEndpointSplit21 F (q+1)
  let R : NativeHochTensorCochains31 (glue F) (q+1) := A.symm (0,(0,C₀))
  let D := (nativeHochActualTensorCochain31 (glue F)).d (q+1) R
  let B := nativeGraphEndpointSplit21 F ((q+1)+1)
  let Φ := nativeKellerMixedSignedHomEquiv21 F q
  let Ψ := nativeKellerMixedSignedHomEquiv21 F (q+1)
  have hAR : A R = ((0,(0,C₀)) : P) := A.apply_symm_apply _
  have hIn : (A R).2.2 = C₀ := congrArg (fun E : P => E.2.2) hAR
  have hOut : (B D).2.2 = nativeGraphEndpointMixedD21 F (q+1) C₀ := rfl
  have hMatch : Ψ ((B D).2.2) =
      nativeKellerMixedIndependentD21 F q (Φ ((A R).2.2)) :=
    nativeKellerMixedIndependentD_match21 F q C₀
  calc
    _ = Ψ ((B D).2.2) := congrArg Ψ hOut.symm
    _ = nativeKellerMixedIndependentD21 F q (Φ ((A R).2.2)) := hMatch
    _ = _ := congrArg (fun C : NativeGraphMixedCoeffs21 F (q+1) =>
      nativeKellerMixedIndependentD21 F q (Φ C)) hIn

#print axioms nativeKellerMixedIndependentD_transport21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
