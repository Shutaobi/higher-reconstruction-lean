import HigherReconstruction.OddRoofDRLiteralTaylorReadback
import HigherReconstruction.HHBCSelectedTaylorFirst

/-! Every positive tail sees the actual singleton of the same direct-sum
Taylor map, and this coefficient is the signed HKR cycle operator. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart
open HigherReconstruction.DiagonalTower (Chain Quasi)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 135000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
  {p r : ℤ}

def liftToOne (hr : 1≤r) (x : Weight.space k I W (p+1) r) : Mixed.Grade k I W 1 p :=
  ⟨x.val,Weight.space_mono hr x.property⟩

theorem readTaylor_one (hs : Swap T) (hr : 1≤r) (x : Weight.space k I W (p+1) r) :
    readTaylor T (fun _ : Fin 1 => p) (fun _ => liftToOne (p:=p) hr x) =
      eval T [(p,x.val)] :=
  (readTaylor_exact T hs (Nat.zero_lt_succ 0) (fun _ : Fin 1 => p)
    (fun _ => liftToOne (p:=p) hr x)).trans
      (congrArg (eval T) (List.ofFn_const 1 (p,x.val)))

def EveryRead : Prop :=
  ∀ r : ℤ, ∀ hr : 1 ≤ r, ∃ f : Chain (source k I W r) (target P .even (W:ℤ) r),
    Quasi f ∧ ∀ (p : ℤ) (x : Weight.space k I W (p+1) r),
      (f.app p x).val = readTaylor T (fun _ : Fin 1 => p) (fun _ => liftToOne (p:=p) hr x) ∧
      (f.app p x).val = Cut.actualFirst P o W (p+1) x.val

theorem everyRead (hs : Swap T) (h : T.SameFirst o) : EveryRead T o := by
  intro r hr
  obtain ⟨f,hf,e⟩ := every_signed h hr
  exact ⟨f,hf,fun p x => ⟨(e p x).1.trans (readTaylor_one (p:=p) T hs hr x).symm,(e p x).2⟩⟩

/-- The very same witness on the actual lifted singleton supplies the
stagewise cochain map; it is not replaced by another quasi-isomorphism. -/
theorem every_from_read (hs : Swap T) (h : EveryRead T o) : Every T := by
  intro r hr
  obtain ⟨f,hf,e⟩ := h r hr
  refine ⟨f,?_,hf⟩
  intro p
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (e p x).1.trans (readTaylor_one (p:=p) T hs hr x)

#print axioms readTaylor_one
#print axioms everyRead
#print axioms every_from_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
