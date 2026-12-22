import HigherReconstruction.DiagonalBRTVFiniteMFLiteralFraming31
import HigherReconstruction.DiagonalBRTVEntryCok

/-! The cokernel of the exact finite-projective odd-to-even map is
identified with the original literal entry cokernel, over the same R.
No assumption on naturality of an independently chosen Orlov model. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
open Characteristic.Upper DiagonalRight FormalDiagonalHessian
universe u v

section Ring
variable {A : Type v} [CommRing A] {f : A} (Q : FiniteMF A f)

abbrev nativeCok31 := Q.E ⧸ LinearMap.range Q.d₁

theorem nativeCok_killed31 (x : nativeCok31 Q) : f • x = 0 := by
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨Q.d₀ z,LinearMap.congr_fun Q.even z⟩
end Ring

variable {k I : Type u} [Field k] [Fintype I] {F : P k I} (Q : FiniteMF (P k I) F)

def framedPowerSeriesCokEq31 : (framedPowerSeriesLabel31 Q).down.cok ≃ₗ[P k I] nativeCok31 Q := by
  let V := (framedPowerSeriesLabel31 Q).down.realize
  let B := framedPowerSeriesMatch31 Q
  have fromProbe : Fold.cok V ≃ₗ[P k I] (framedPowerSeriesLabel31 Q).down.cok := by
    have e := Z2.equivalentCok V
    change Fold.cok V ≃ₗ[P k I] (fold (framedPowerSeriesLabel31 Q).down.realize).cok at e
    rw [(framedPowerSeriesLabel31 Q).down.left] at e
    exact e
  let toDirect : Fold.cok V ≃ₗ[P k I] nativeCok31 Q :=
    Submodule.Quotient.equiv _ _ B.even (by
      erw [← LinearMap.range_comp]
      refine (congrArg LinearMap.range (show B.even.toLinearMap.comp (Fold.d₁ V) =
        Q.d₁.comp B.odd.toLinearMap from LinearMap.ext B.left)).trans ?_
      exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))
  exact fromProbe.symm.trans toDirect

#print axioms nativeCok_killed31
#print axioms framedPowerSeriesCokEq31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open Z2.FiniteMF
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : Z2.FiniteMF (P k I) F)

def finiteMFCokR31 : Coh R where
  M := nativeCok31 Q
  mod := s.descend (nativeCok_killed31 Q)
  finite := by
    letI : Module.Finite (P k I) (nativeCok31 Q) :=
      Module.Finite.of_surjective (LinearMap.range Q.d₁).mkQ (Submodule.mkQ_surjective _)
    exact s.finite_descend (nativeCok_killed31 Q)

def finiteMFDescendEquiv31
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module (P k I) M] [Module (P k I) N]
    (hM : ∀ z : M, F • z = 0) (hN : ∀ z : N, F • z = 0) (e₀ : M ≃ₗ[P k I] N) :
    letI := s.descend hM
    letI := s.descend hN
    M ≃ₗ[R] N := by
  letI := s.descend hM
  letI := s.descend hN
  let g : M →ₗ[R] N := s.descendMap hM hN e₀.toLinearMap
  refine LinearEquiv.ofBijective g ⟨?_,?_⟩
  · intro a b hab
    exact e₀.injective hab
  · intro b
    obtain ⟨a,ha⟩ := e₀.surjective b
    exact ⟨a,ha⟩

def framedPowerSeriesCokR31 :
    (s.entryCok (framedPowerSeriesLabel31 Q).down).M ≃ₗ[R] (finiteMFCokR31 s Q).M :=
  finiteMFDescendEquiv31 s (framedPowerSeriesLabel31 Q).down.killed (nativeCok_killed31 Q)
    (framedPowerSeriesCokEq31 Q)

#print axioms finiteMFCokR31
#print axioms framedPowerSeriesCokR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
