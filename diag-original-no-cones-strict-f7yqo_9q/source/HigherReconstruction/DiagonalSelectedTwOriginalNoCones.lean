import HigherReconstruction.DiagonalSelectedTwOrdinaryGrade
import HigherReconstruction.DiagonalSelectedTwAdjustedChoice
import HigherReconstruction.DiagonalSelectedTwLiteralEntry

/-! Construct the two adjusted comparison arrows directly on their
original models. The forward theorem needs the actual PV
identifications and OnPerfect, but not a triangulation dictionary
for the ordinary module enhancement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.ByGrade
open PointRecovery PointRecovery.Morita BRTV HHPrimitive
open ResidueDual.Node.Chart (Equation Morse)
open HigherReconstruction.Periodic (Cat)
open PeifferBar.Adjoined.Modifying.OneCurve.Four
open PrimeGrowth.Hypersurface
open scoped Classical

universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Y Y' : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  {Δ : ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N], Y'.O}

set_option maxHeartbeats 5500000
set_option maxRecDepth 9900
set_option synthInstance.maxHeartbeats 240000

/-- The exact adjusted comparison on the original quotient. The
Orlov leg and Entry law are the transported original ones; only PV
on the one specified adjusted presentation remains an input. -/
def adjusted_comparison_no_cones {E : Equation k I R}
    (a : Models E Y Γ) (M : Morse k) (roots : Block.RootCondition k)
    (px : Koszul (Source.presentation (E.split M) (E.chart M)) a.singular) :
    Singularity.Comparison (E.split M) (E.chart M) a.singular := by
  let r := (Models.lift_at (E := E) M roots).some
  exact ⟨r.adjusted a.ordinary_orlov E.nz,
    r.normalized a.ordinary_orlov E.nz a.ordinary_entry, px⟩

theorem reconstruct_original_models_no_cones {E : Equation k I R} {F : Equation k J S}
    (a : Models E Y Γ) (b : Models F Y' Δ) (M : Morse k)
    (px : Koszul (Source.presentation (E.split M) (E.chart M)) a.singular)
    (py : Koszul (Source.presentation (F.split M) (F.chart M)) b.singular)
    (roots : Block.RootCondition k) (d : Data E F M a.singular h l K)
    (p : OnPerfect b.singular.supported a.singular.supported) :
    E.MinimalContact F M ∧
    (∀ n, Dimension R n → Dimension S n →
      Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) ∧
    (PrimeGrowth.Three R → PrimeGrowth.Three S →
      Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  let X : Singularity.Comparison (E.split M) (E.chart M) a.singular :=
    adjusted_comparison_no_cones a M roots px
  let X' : Singularity.Comparison (F.split M) (F.chart M) b.singular :=
    adjusted_comparison_no_cones b M roots py
  exact reconstruct (E := E) (F := F) (M := M) (roots := roots)
    (d := d) (X := X) (X' := X') p

#print axioms adjusted_comparison_no_cones
#print axioms reconstruct_original_models_no_cones
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.ByGrade
end
