import HigherReconstruction.DiagonalBRTVFiniteMFFramePartCoordinates31
import HigherReconstruction.DiagonalBRTVFiniteMFFramedCoker31

/-! Literal matrix cokernels and direct finite-projective cokernels
have the same actual ordinary arrow, natural in the strict even maps. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
open FormalDiagonalHessian
universe u v
set_option maxRecDepth 4800

section Ring
variable {A : Type v} [CommRing A] {f : A} {Q T : FiniteMF A f}

def nativeCokMap31 (x : Q.E →ₗ[A] T.E) (y : Q.O →ₗ[A] T.O)
    (h₁ : T.d₁.comp y = x.comp Q.d₁) : nativeCok31 Q →ₗ[A] nativeCok31 T :=
  (LinearMap.range Q.d₁).mapQ _ x (by
    rintro _ ⟨z,rfl⟩
    exact ⟨y z,LinearMap.congr_fun h₁ z⟩)
end Ring

variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (Q : FiniteMF (P k I) F)

def framedPowerSeriesCokCoord31 :
    (framedPowerSeriesLabel31 Q).down.cok ≃ₗ[P k I] nativeCok31 Q :=
  Submodule.Quotient.equiv _ _ (frameEvenPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q)) (by
    erw [← LinearMap.range_comp]
    refine (congrArg LinearMap.range (show
        (frameEvenPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q)).toLinearMap.comp
            (framedPowerSeriesLabel31 Q).down.d₁ =
          Q.d₁.comp (frameOddPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q)).toLinearMap
      from LinearMap.ext (framePart_d₁31 (powerEvenBasis31 Q) (powerOddBasis31 Q)))).trans ?_
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))

theorem framedPowerSeriesCokCoord_mk31
    (z : (framedPowerSeriesLabel31 Q).down.size.part (P k I) 0) :
    framedPowerSeriesCokCoord31 Q ((LinearMap.range (framedPowerSeriesLabel31 Q).down.d₁).mkQ z) =
      (LinearMap.range Q.d₁).mkQ (frameEvenPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q) z) :=
  rfl

variable {Q} {T : FiniteMF (P k I) F}

theorem framedPowerSeriesCokCoord_natural31
    (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (h₀ : T.d₀.comp x = y.comp Q.d₀) (h₁ : T.d₁.comp y = x.comp Q.d₁) :
    (framedPowerSeriesCokCoord31 T).toLinearMap.comp
        (literalClosedToCoker31 (algebraMap k (P k I)) (framedPowerSeriesClosed31 x y h₀ h₁)) =
      (nativeCokMap31 x y h₁).comp (framedPowerSeriesCokCoord31 Q).toLinearMap := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := (LinearMap.range (framedPowerSeriesLabel31 Q).down.d₁).mkQ_surjective u
  change framedPowerSeriesCokCoord31 T
      (literalClosedToCoker31 (algebraMap k (P k I)) (framedPowerSeriesClosed31 x y h₀ h₁)
        ((LinearMap.range (framedPowerSeriesLabel31 Q).down.d₁).mkQ z)) =
    nativeCokMap31 x y h₁
      (framedPowerSeriesCokCoord31 Q ((LinearMap.range (framedPowerSeriesLabel31 Q).down.d₁).mkQ z))
  rw [literalClosedToCoker_mk31,framedPowerSeriesCokCoord_mk31,framedPowerSeriesCokCoord_mk31]
  exact congrArg ((LinearMap.range T.d₁).mkQ) (framedPowerSeriesEvenBlock31 x y h₀ h₁ z)

#print axioms nativeCokMap31
#print axioms framedPowerSeriesCokCoord31
#print axioms framedPowerSeriesCokCoord_natural31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open Z2.FiniteMF
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {Q T : Z2.FiniteMF (P k I) F}

def framedPowerSeriesCokCoordR31 (Q : Z2.FiniteMF (P k I) F) :
    (s.entryCok (framedPowerSeriesLabel31 Q).down).M ≃ₗ[R] (finiteMFCokR31 s Q).M :=
  LinearEquiv.ofBijective
    (s.descendMap (framedPowerSeriesLabel31 Q).down.killed (nativeCok_killed31 Q)
      (framedPowerSeriesCokCoord31 Q).toLinearMap) (framedPowerSeriesCokCoord31 Q).bijective

def nativeCokRMap31 (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (h₁ : T.d₁.comp y = x.comp Q.d₁) :
    (finiteMFCokR31 s Q).M →ₗ[R] (finiteMFCokR31 s T).M :=
  s.descendMap (nativeCok_killed31 Q) (nativeCok_killed31 T) (nativeCokMap31 x y h₁)

theorem framedPowerSeriesCokCoordR_natural31
    (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (h₀ : T.d₀.comp x = y.comp Q.d₀) (h₁ : T.d₁.comp y = x.comp Q.d₁) :
    (framedPowerSeriesCokCoordR31 s T).toLinearMap.comp
        (s.onLiteralClosedCoker31 (framedPowerSeriesClosed31 x y h₀ h₁)) =
      (nativeCokRMap31 s x y h₁).comp (framedPowerSeriesCokCoordR31 s Q).toLinearMap :=
  LinearMap.ext fun z => LinearMap.congr_fun (framedPowerSeriesCokCoord_natural31 x y h₀ h₁) z

#print axioms framedPowerSeriesCokCoordR31
#print axioms nativeCokRMap31
#print axioms framedPowerSeriesCokCoordR_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
