import HigherReconstruction.OddRoofDRLiteralTaylorLift

/-! Read the same full signed coalgebra map on the orbit of every ordered
homogeneous word. Its one-projection is literally the original Taylor
coefficient; no hidden factorial or interchangeable representative. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 135000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n : ℕ} (T : Series P W)
local notation "A" => Mixed.Grade k I W 1
local notation "r₀" => (fun _ : Fin n => (1 : ℤ))

def homogeneousInput (d : Fin n → ℤ) (x : ∀ i, A (d i)) : sourceCarrier k I W :=
  sourceInclude n (SourcePair.sourceOrbit (k:=k) (I:=I) (W:=W) n
    (Mixed.pureInput r₀ d x))

def readTaylor (d : Fin n → ℤ) (x : ∀ i, A (d i)) : Arrays P :=
  core (P:=P) (W:=W)
    (projection P W 1 (canonicalTaylor T (homogeneousInput d x))).val

theorem readTaylor_exact (hs : Swap T) (hn : 0<n)
    (d : Fin n → ℤ) (x : ∀ i, A (d i)) :
    readTaylor T d x = eval T (words d r₀ x) := by
  rw [readTaylor,homogeneousInput,canonicalTaylor_read,TaylorCanonicalCut.F_read]
  have e : (SourceQuotient.fromInvariant T 1 (by norm_num) 1
      (SourcePair.sourceOrbit n (Mixed.pureInput r₀ d x))).val =
      Mixed.assemble T r₀ (fun _ => le_rfl) 1 (Mixed.pureInput r₀ d x) :=
    LinearMap.congr_fun (TaylorFixedSplit.orbit_read (n:=n) T 1) (Mixed.pureInput r₀ d x)
  rw [e,← LinearMap.comp_apply,Mixed.assemble_core T r₀ (fun _ => le_rfl) hs hn,
    Mixed.totalTaylor_at]

theorem readTaylor_filtered (hs : Swap T) (hn : 0<n)
    (d a : Fin n → ℤ) (x : ∀ i, A (d i)) (ha : ∀ i, 1≤a i)
    (hx : ∀ i, (x i).val ∈ Weight.space k I W (d i+1) (a i)) :
    readTaylor T d x ∈ tail P .even (W:ℤ) (∑ i, a i) ((∑ i, d i)+1) := by
  rw [readTaylor_exact T hs hn]
  exact Shift.filtered T (fun i => (d i,(x i).val)) a ha hx

theorem readTaylor_repeated (hs : Swap T) (x : Weight.Pos k I W 1) (m : ℕ) :
    ((Nat.factorial (m+1):k)⁻¹) • readTaylor T (fun _ : Fin (m+1) => 0) (fun _ => x) =
      summand T x.val m := by
  rw [readTaylor_exact T hs (Nat.zero_lt_succ m),words,List.ofFn_const,summand]

#print axioms readTaylor_exact
#print axioms readTaylor_filtered
#print axioms readTaylor_repeated
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
