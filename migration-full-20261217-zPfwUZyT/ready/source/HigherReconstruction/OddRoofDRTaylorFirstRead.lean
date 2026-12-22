import HigherReconstruction.HHBCSelectedTaylorChain

/-! Identification of the unary term of the canonical fixed Taylor map
with the exact shifted signed HKR cycle operator. No independent linear
arrow can be substituted in this comparison. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFirstRead
open TargetAction DiscChart
open Grid.Sym
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxSynthPendingDepth 8

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "A" => Mixed.Grade k I W 1
local notation "J" => SourcePair.SourceFixed k I W

def input (p : ℤ) (x : Weight.space k I W (p+1) 1) : J 1 :=
  (SourcePair.sourceOrbit (k:=k) (I:=I) (W:=W) 1)
    (Mixed.pureInput (fun _ : Fin 1 => 1) (fun _ => p) (fun _ => x))

omit [CharZero k] [Fintype I] in
theorem input_read (p : ℤ) (x : Weight.space k I W (p+1) 1) :
    (input p x).val =
      Mixed.pureInput (fun _ : Fin 1 => 1) (fun _ => p) (fun _ => x) := by
  change (Action.orbit (TargetAction.signed (k:=k) A 1)) _ = _
  rw [Action.orbit_apply,Fintype.sum_unique]
  change TargetAction.act A (default : Equiv.Perm (Fin 1)) _ = _
  rw [show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _,
    TargetAction.act_one,LinearMap.id_apply]

theorem canonical_first_eval (hs : Swap T) (p : ℤ)
    (x : Weight.space k I W (p+1) 1) :
    core (TaylorCanonicalCut.F T 1 1 (input p x)).val = eval T [(p,x.val)] := by
  rw [TaylorCanonicalCut.F_read,SourceQuotient.invariant_factorial,input_read]
  change core (((Nat.factorial 1:k)⁻¹) •
    Mixed.assemble T (fun _ : Fin 1 => 1) (fun _ => le_rfl) 1
      (Mixed.pureInput (fun _ => 1) (fun _ => p) (fun _ => x))) = _
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul]
  rw [← LinearMap.comp_apply,Mixed.assemble_core T _ _ hs (by decide),Mixed.totalTaylor_at]
  congr 1

theorem canonical_first_signed (hs : Swap T) (h : T.SameFirst o) (p : ℤ)
    (x : Weight.space k I W (p+1) 1) :
    core (TaylorCanonicalCut.F T 1 1 (input p x)).val = Cut.actualFirst P o W (p+1) x.val :=
  (canonical_first_eval T hs p x).trans (shifted_single h le_rfl x)

#print axioms canonical_first_eval
#print axioms canonical_first_signed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFirstRead
