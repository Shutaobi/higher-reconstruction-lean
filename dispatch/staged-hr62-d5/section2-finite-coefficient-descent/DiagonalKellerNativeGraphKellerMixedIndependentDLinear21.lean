import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedDTransport21

/-! The actual independent mixed differential, preserving its
literal face-sum function. The all-coefficient comparison proves
linearity by conjugation through the very same numbered
coefficient equivalence and original mixed cochain differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedIndependentD_conjugacy21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) :
    nativeKellerMixedIndependentD21 F q C =
      nativeKellerMixedSignedHomEquiv21 F (q+1)
        ((nativeGraphEndpointMixedCochain21 F).d (q+1)
          ((nativeKellerMixedSignedHomEquiv21 F q).symm C)) := by
  let Φ := nativeKellerMixedSignedHomEquiv21 F q
  let Ψ := nativeKellerMixedSignedHomEquiv21 F (q+1)
  let d : NativeGraphMixedCoeffs21 F (q+1) →ₗ[k] NativeGraphMixedCoeffs21 F ((q+1)+1) :=
    (nativeGraphEndpointMixedCochain21 F).d (q+1)
  let D := nativeKellerMixedIndependentD21 F q
  have h : Ψ (d (Φ.symm C)) = D (Φ (Φ.symm C)) :=
    nativeKellerMixedIndependentD_transport21 F q (Φ.symm C)
  have hRead : D (Φ (Φ.symm C)) = D C := congrArg D (Φ.apply_symm_apply C)
  exact hRead.symm.trans h.symm

def nativeKellerMixedIndependentDLinear21 (q : ℤ) :
    NativeGraphKellerLiteralHomProduct21 F q →ₗ[k] NativeGraphKellerLiteralHomProduct21 F (q+1) := by
  let Φ := nativeKellerMixedSignedHomEquiv21 F q
  let Ψ := nativeKellerMixedSignedHomEquiv21 F (q+1)
  let d : NativeGraphMixedCoeffs21 F (q+1) →ₗ[k] NativeGraphMixedCoeffs21 F ((q+1)+1) :=
    (nativeGraphEndpointMixedCochain21 F).d (q+1)
  let T₀ : NativeGraphKellerLiteralHomProduct21 F q →ₗ[k] NativeGraphKellerLiteralHomProduct21 F (q+1) :=
    Ψ.toLinearMap.comp (d.comp Φ.symm.toLinearMap)
  have h (C : NativeGraphKellerLiteralHomProduct21 F q) :
      nativeKellerMixedIndependentD21 F q C = T₀ C :=
    nativeKellerMixedIndependentD_conjugacy21 F q C
  exact
    { toFun := nativeKellerMixedIndependentD21 F q
      map_add' := by
        intro X Y
        calc
          _ = T₀ (X+Y) := h (X+Y)
          _ = T₀ X+T₀ Y := map_add T₀ X Y
          _ = _ := congrArg₂ (·+·) (h X).symm (h Y).symm
      map_smul' := by
        intro a X
        calc
          _ = T₀ (a • X) := h (a • X)
          _ = a • T₀ X := map_smul T₀ a X
          _ = _ := congrArg (a • ·) (h X).symm }

theorem nativeKellerMixedIndependentDLinear_apply21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) :
    nativeKellerMixedIndependentDLinear21 F q C = nativeKellerMixedIndependentD21 F q C := rfl

#print axioms nativeKellerMixedIndependentD_conjugacy21
#print axioms nativeKellerMixedIndependentDLinear21
#print axioms nativeKellerMixedIndependentDLinear_apply21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
