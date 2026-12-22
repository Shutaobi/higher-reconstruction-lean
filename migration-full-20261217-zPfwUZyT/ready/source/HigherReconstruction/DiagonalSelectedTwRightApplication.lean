import HigherReconstruction.DiagonalSelectedTwRightComplete
import HigherReconstruction.DiagonalSelectedTwSmallYoneda
/-! The actual ambient target for the mixed comparison. No assumption
of pretriangulated or Karoubi completion on a Type 1 object set. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive
open ResidueDual.Node.Chart (Equation Morse)
open PrimeGrowth.Hypersurface
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 9900


omit [CharZero h] [Uncountable h] in
theorem right_target : YonedaAt h := by
  intro L
  exact ⟨DGRight.category (DGRight.src L),⟨DGRight.yoneda L⟩,(DGRight.envelope L).2⟩

variable (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (src : BRTVon Z) (tgt : BRTVon W) (roots : Block.RootCondition k)
    (d : Data E F M Z h l K)

include src tgt d in
/-- The original (i) → (ii) with no extra target or small
completion hypothesis. Yoneda is applied to the actual mixed table
obtained from the common field and the original equivalence. -/
theorem original (p : OnPerfect W.supported Z.supported) :
    E.OriginalProfile F M :=
  profile E F M src tgt d right_target p

include src tgt d roots in
theorem reconstruct (p : OnPerfect W.supported Z.supported) :
    E.MinimalContact F M ∧
    (∀ n, Dimension R n → Dimension S n →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) ∧
    (PrimeGrowth.Three R → PrimeGrowth.Three S →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  have m := E.exact_minimal F M roots (original E F M src tgt d p)
  have out (n : ℕ) (x : Dimension R n) (y : Dimension S n) := E.equal_dimension F M x y m
  exact ⟨m,out,fun x y => out 3 (three_chains.mpr x) (three_chains.mpr y)⟩

#print axioms right_target
#print axioms original
#print axioms reconstruct
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small
end
