import HigherReconstruction.DiagonalBRTVAffine
import HigherReconstruction.DiagonalBRTVQuotient
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Tactic.Ring

/-! The actual two-degree coefficient K(P,F), with degree -1 square
zero, dε=F and the same π as multiplicative augmentation. This is not
flatness of the graph map P[t]→P. The companion leaf identifies the
coordinates and augmentation with the existing strict free line. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}

abbrev actualCartierCoeff31 (k I : Type u) [Field k] :=
  TrivSqZeroExt (P k I) (P k I)

def actualCartierCoeffD31 (F : P k I) (x : actualCartierCoeff31 k I) : actualCartierCoeff31 k I :=
  TrivSqZeroExt.inl (F * x.snd)

def actualCartierCoeffParity31 (x : actualCartierCoeff31 k I) : actualCartierCoeff31 k I :=
  ⟨x.fst,-x.snd⟩

def actualCartierCoeffEpsilon31 : actualCartierCoeff31 k I :=
  TrivSqZeroExt.inr 1

theorem actualCartierCoeffD_eps31 (F : P k I) :
    actualCartierCoeffD31 F (actualCartierCoeffEpsilon31 (k:=k) (I:=I)) =
      TrivSqZeroExt.inl F := by
  change TrivSqZeroExt.inl (F * 1) = TrivSqZeroExt.inl F
  rw [mul_one]

theorem actualCartierCoeffD_sq31 (F : P k I) (x : actualCartierCoeff31 k I) :
    actualCartierCoeffD31 F (actualCartierCoeffD31 F x) = 0 := by
  change TrivSqZeroExt.inl (F * 0) = 0
  rw [mul_zero,TrivSqZeroExt.inl_zero]

theorem actualCartierCoeffEpsilon_sq31 :
    (actualCartierCoeffEpsilon31 (k:=k) (I:=I)) *
      actualCartierCoeffEpsilon31 = 0 := by
  apply TrivSqZeroExt.ext
  · change (0 : P k I) * 0 = 0
    rw [mul_zero]
  · change (0 : P k I) * 1 + 1 * 0 = 0
    rw [zero_mul,mul_zero,add_zero]

theorem actualCartierCoeffD_leibniz31 (F : P k I) (x y : actualCartierCoeff31 k I) :
    actualCartierCoeffD31 F (x*y) = actualCartierCoeffD31 F x * y +
      actualCartierCoeffParity31 x * actualCartierCoeffD31 F y := by
  apply TrivSqZeroExt.ext
  · change F * (x.fst*y.snd + x.snd*y.fst) =
      (F*x.snd)*y.fst + x.fst*(F*y.snd)
    ring
  · change (0 : P k I) = ((F*x.snd)*y.snd + 0*y.fst) + (x.fst*0 + (-x.snd)*(F*y.snd))
    ring

def actualCartierCoeffAug31 (s : Fibre k R F) : actualCartierCoeff31 k I →+* R :=
  s.π.toRingHom.comp (TrivSqZeroExt.fstHom (P k I) (P k I) (P k I)).toRingHom

theorem actualCartierCoeffAug_read31 (s : Fibre k R F) (x : actualCartierCoeff31 k I) :
    actualCartierCoeffAug31 s x = s.π x.fst := rfl

theorem actualCartierCoeffAug_kills_d31 (s : Fibre k R F) (x : actualCartierCoeff31 k I) :
    actualCartierCoeffAug31 s (actualCartierCoeffD31 F x) = 0 := by
  change s.π (F*x.snd) = 0
  rw [map_mul,s.kill,zero_mul]

#print axioms actualCartierCoeffD_eps31
#print axioms actualCartierCoeffD_sq31
#print axioms actualCartierCoeffEpsilon_sq31
#print axioms actualCartierCoeffD_leibniz31
#print axioms actualCartierCoeffAug31
#print axioms actualCartierCoeffAug_kills_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
