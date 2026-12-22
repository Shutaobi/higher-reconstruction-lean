import HigherReconstruction.DiagonalBRTVFiniteMFFramedEven31
import HigherReconstruction.DiagonalBRTVFormalProj
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Actual degree-zero closed arrows on the original literal
power-series factorization labels, without any abstract replacement of
the two parity modules or their differentials. -/

noncomputable section
open scoped Classical
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF

open FormalDiagonalHessian DiagonalWeights
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (Q : FiniteMF (P k I) F)
set_option maxRecDepth 4000

def powerEvenBasis31 : Module.Basis (Fin (Module.finrank (P k I) Q.E)) (P k I) Q.E := by
  letI := Plane.projective (k:=k) (I:=I) (M:=Q.E)
  exact Module.finBasis (P k I) Q.E

def powerOddBasis31 : Module.Basis (Fin (Module.finrank (P k I) Q.O)) (P k I) Q.O := by
  letI := Plane.projective (k:=k) (I:=I) (M:=Q.O)
  exact Module.finBasis (P k I) Q.O

def framedPowerSeriesLabel31 : Z2.Label F :=
  ULift.up (Q.framed (powerEvenBasis31 Q) (powerOddBasis31 Q))

def framedPowerSeriesMatch31 :
    Q.Match (framedPowerSeriesLabel31 Q).down.realize :=
  ⟨Q.unpackE (powerEvenBasis31 Q) (powerOddBasis31 Q),
    Q.unpackO (powerEvenBasis31 Q) (powerOddBasis31 Q),
    Q.d₁_apply (powerEvenBasis31 Q) (powerOddBasis31 Q),
    Q.d₀_apply (powerEvenBasis31 Q) (powerOddBasis31 Q)⟩

variable {Q} {T : FiniteMF (P k I) F}

def framedPowerSeriesRow31 (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O) :
    ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (framedPowerSeriesLabel31 Q) (framedPowerSeriesLabel31 T)).X 0 :=
  ⟨framedEvenMatrix31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) x y,
    framedEvenMatrix_grade31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) x y⟩

def framedPowerSeriesClosed31 (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (h₀ : T.d₀.comp x = y.comp Q.d₀) (h₁ : T.d₁.comp y = x.comp Q.d₁) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap
      (framedPowerSeriesLabel31 Q) (framedPowerSeriesLabel31 T) 0 := by
  refine ⟨framedPowerSeriesRow31 x y,?_⟩
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I))
    (((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (framedPowerSeriesLabel31 Q) (framedPowerSeriesLabel31 T)).d 0
        (framedPowerSeriesRow31 x y)) = 0
  rw [Z2.entry_d]
  exact sub_eq_zero.mpr
    (framedEvenMatrix_comm31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) x y h₀ h₁)

theorem framedPowerSeriesClosed_raw31 (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (h₀ : T.d₀.comp x = y.comp Q.d₀) (h₁ : T.d₁.comp y = x.comp Q.d₁) :
    Z2.raw (algebraMap k (P k I)) (framedPowerSeriesClosed31 x y h₀ h₁).val =
      framedEvenMatrix31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
        (powerEvenBasis31 T) (powerOddBasis31 T) x y := rfl

#print axioms framedPowerSeriesLabel31
#print axioms framedPowerSeriesMatch31
#print axioms framedPowerSeriesClosed31
#print axioms framedPowerSeriesClosed_raw31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
