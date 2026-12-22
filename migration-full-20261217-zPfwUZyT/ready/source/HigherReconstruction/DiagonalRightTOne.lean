import HigherReconstruction.DiagonalRightKoszul
import HigherReconstruction.DiagonalRightShift
import HigherReconstruction.DiagonalTOne

/-!
# Natural Δ⊗T₁ comparison on the actual dg probe system

The coefficient ring is S₀. All arrows are S-linear maps of arbitrary
integer degree, not only chain maps. The natural comparison is built by
dropping Koszul generators, then splitting the actual residue rows.
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalResidue DiagonalEnd DiagonalExterior DiagonalPhi
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {F : MvPowerSeries I (Periodic k)} (h : Nonlinear F)

abbrev curvature (F : MvPowerSeries I (Periodic k)) : S k I := period * put (difference F)
abbrev probes (F : MvPowerSeries I (Periodic k)) := source (Coeff k I) (curvature F)
abbrev deltaR (F : MvPowerSeries I (Periodic k)) := rep (diagonal F)
abbrev sliceR (a : ℤ) := rep (residue F h.zero a)
abbrev blockR (j : Leg I) := K (sliceR h (len I j)) (1-ratio)
abbrev blocksR := many (blockR h)
abbrev layer (F : MvPowerSeries I (Periodic k)) (r : ℕ) :=
  tensor (deltaR F) (entries (Periodic k) r (axes I))

variable [DecidableEq I]

def baseLeg (U : (probes F).Obj) :
    DiagonalTower.Chain ((layer F 0).c U) ((blocksR h).c U) :=
  (tensorToBlocks h U.obj).comp (adapter (deltaR F) U 0 (axes I))

theorem baseLeg_apply (U : (probes F).Obj) (n : ℤ) (x : ((layer F 0).c U).X n) :
    (baseLeg h U).app n x = (toBlocks h U.obj).app n
      (peel (deltaR F) U n (entries (Periodic k) 0 (axes I)) x) := by
  exact congrArg ((toBlocks h U.obj).app n) (adapter_peel (deltaR F) U 0 (axes I) n x)

def firstComparison : Natural (layer F 0) (blocksR h) where
  atObj := baseLeg h
  natural {U V} n q t e f x := by
    rw [baseLeg_apply,baseLeg_apply]
    change (toBlocks h U.obj).app t (peel (deltaR F) U t _
      ((tensor (deltaR F) _).act n q t e f x)) = _
    rw [peel_nat]
    rfl

theorem first_quasi : (firstComparison h).QuasiIso := by
  intro U
  exact (tensor_quasi h U.obj U.frame).comp
    (DiagonalTriangle.bij_quasi _ _ (adapter_iso (deltaR F) U 0 (axes I)))

theorem from_residue (Y : ModuleR (probes F))
    (g : Generated Y (sliceR h 0)) (r : ℕ) : Generated Y (layer F r) := by
  have hb : Generated Y (blocksR h) := by
    apply Generated.sum
    intro j
    have g' := residue_generated h.zero Y g (len I j)
    exact Generated.cone (scale _ (1-ratio)) g' g'
  have ht := Generated.back (firstComparison h) (first_quasi h) hb
  have ht' : Generated Y (tensor (deltaR F) ((axes I).map (fun i => (X i : Coeff k I)))) := by
    simpa only [layer,entries,zero_add,pow_one] using ht
  exact Generated.allPowers (deltaR F) (fun i : I ⊕ I => X i) (fun _ => r) (axes I) ht'

theorem all_layers (r : ℕ) : Generated (sliceR h 0) (layer F r) :=
  from_residue h _ Generated.base r

#print axioms from_residue
#print axioms all_layers
#print axioms firstComparison
#print axioms first_quasi
end
end HigherReconstruction.DiagonalRight
