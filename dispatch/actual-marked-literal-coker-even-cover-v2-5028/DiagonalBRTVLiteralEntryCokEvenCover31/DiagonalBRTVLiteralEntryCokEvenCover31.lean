import HigherReconstruction.DiagonalBRTVEntryCok
import HigherReconstruction.HHPeriodStable

/-! The actual even-part basis of the original literal matrix
factorization gives the finite free R-cover of its actual Coker.
Its descended coordinates are checked against the original quotient
of the odd-to-even map. No unspecified finite-module cover is selected. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
variable {n : ℕ} (b : Module.Basis (Fin n) (P k I) (Q.size.part (P k I) 0))
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

def entryCokEvenFreeMapOfBasis31 : (Fin n → R) →ₗ[R] (s.entryCok Q).M := by
  letI : Module R Q.cok := s.descend Q.killed
  let f := (LinearMap.range Q.d₁).mkQ
  refine { toFun := fun x => ∑ i, x i • f (b i), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change (∑ i, (x i + y i) • f (b i)) = _
    simp only [add_smul, Finset.sum_add_distrib]
  · intro c x
    change (∑ i, (c * x i) • f (b i)) = c • ∑ i, x i • f (b i)
    simp only [mul_smul, Finset.smul_sum]

theorem entryCokEvenFreeMapOfBasis_read31 (u : Q.size.part (P k I) 0) :
    entryCokEvenFreeMapOfBasis31 s Q b (fun i => s.π (b.repr u i)) =
      ((LinearMap.range Q.d₁).mkQ u : (s.entryCok Q).M) := by
  letI : Module R Q.cok := s.descend Q.killed
  let f := (LinearMap.range Q.d₁).mkQ
  change (∑ i, s.π (b.repr u i) • (f (b i) : (s.entryCok Q).M)) = f u
  calc
    _ = ∑ i, f ((b.repr u i) • b i) := Finset.sum_congr rfl (fun i _ =>
      (s.descended Q.killed (b.repr u i) (f (b i))).trans (map_smul f _ _).symm)
    _ = f (∑ i, (b.repr u i) • b i) := (map_sum f _ _).symm
    _ = f u := congrArg f (b.sum_repr u)

def entryCokEvenCoverOfBasis31 : HigherReconstruction.Periodic.Support.Cover R (s.entryCok Q).M where
  n := n
  π := entryCokEvenFreeMapOfBasis31 s Q b
  onto y := by
    obtain ⟨u,hu⟩ := (LinearMap.range Q.d₁).mkQ_surjective (show Q.cok from y)
    exact ⟨fun i => s.π (b.repr u i), (entryCokEvenFreeMapOfBasis_read31 s Q b u).trans hu⟩

def actualLiteralEntryCokEvenCover31 : HigherReconstruction.Periodic.Support.Cover R (s.entryCok Q).M := by
  classical
  let B := (Fold.basis Q.realize 0).map (selectIso Q.realize 0)
  exact entryCokEvenCoverOfBasis31 s Q (B.reindex (Fintype.equivFin _))

#print axioms entryCokEvenFreeMapOfBasis31
#print axioms entryCokEvenFreeMapOfBasis_read31
#print axioms entryCokEvenCoverOfBasis31
#print axioms actualLiteralEntryCokEvenCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
