import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.OddRoofPowerSplice

/-! The source Q on the polynomial logarithmic Lie SUBALGEBRA used by the
chosen-palette caller. It is the restriction of minus the original Schouten
insertion, before any Taylor map, target projection or graph weight. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalSourceQ31
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof HigherReconstruction.OddRoof.DiscChart
open PolyComparison.Flow PolyComparison Grid Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open scoped Classical TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- Logarithmic polynomial inputs form a subspace, not a quotient of the
Laurent algebra. Signed invariant norms of these words are the generators. -/
def logPart (k I : Type) [Field k] [CharZero k] (n : ℕ) : Submodule k (Inv k I n) :=
  Submodule.span k {z | ∃ X : Fin n → Weight.Key I, (∀ i, 0 ≤ (X i).r) ∧ polarized k X = z}

private theorem signed_splice (o : Weight.Labels I) {b : ℕ}
    (X : Fin 2 → Weight.Key I) (Y : Fin b → Weight.Key I) :
    (-1:k) • (splice (W:=2) (by decide) k o b
      ((polarized k X).val ⊗ₜ[k] (polarized k Y).val)) =
      ∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (X 0) (X 1),
        Grid.CFSource.B o k (X 0) (X 1) t • polarized k (prepend t Y) := by
  rw [splice_word, Finset.smul_sum]
  unfold Unsuspend.support
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : Grid.CFSource.B o k (X 0) (X 1) t = 0
  · rw [if_neg (not_not.mpr h)]
    have e : Weight.entry t (Grid.pair o k (X 0) (X 1)) = 0 := by
      rw [Grid.CFSource.match_entry] at h
      exact neg_eq_zero.mp h
    rw [e,zero_smul,smul_zero]
  · rw [if_pos h,Grid.CFSource.match_entry,smul_smul,neg_one_mul]

/-- The original binary source, on the actual (undivided) invariant tensor
before `evaluate`: all proper size-two extractions, every true B coefficient,
and precisely the original unshuffle sign. -/
theorem physical_insert (o : Weight.Labels I) {b : ℕ} (X : Fin (2+b) → Weight.Key I) :
    (-1:k) • (insertQ (W:=2) (by decide) k o b (polarized k X)) =
      ∑ τ : Cuts 2 b, Grid.Sym.orientation k X τ.val •
        (let U : Fin 2 → Weight.Key I := left (X ∘ τ.val)
         let V : Fin b → Weight.Key I := right (X ∘ τ.val)
         ∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (U 0) (U 1),
           Grid.CFSource.B o k (U 0) (U 1) t • polarized k (prepend t V)) := by
  change (-1:k) • (splice (W:=2) (by decide) k o b (delta k (Weight.Key I) 2 b (polarized k X).val)) = _
  rw [deconcatenate,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [map_smul,smul_comm (-1:k) (Grid.Sym.orientation k X τ.val),signed_splice]

private theorem closed (o : Weight.Labels I) (b : ℕ) :
    logPart k I (2+b) ≤ (logPart k I (1+b)).comap ((-1:k) • (insertQ (W:=2) (by decide) k o b)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,hX,rfl⟩
  change (-1:k) • (insertQ (W:=2) (by decide) k o b (polarized k X)) ∈ logPart k I (1+b)
  rw [physical_insert]
  apply Submodule.sum_mem
  intro τ _
  apply Submodule.smul_mem
  let U : Fin 2 → Weight.Key I := left (X ∘ τ.val)
  let V : Fin b → Weight.Key I := right (X ∘ τ.val)
  change (∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (U 0) (U 1),
    Grid.CFSource.B o k (U 0) (U 1) t • polarized k (prepend t V)) ∈ _
  apply Submodule.sum_mem
  intro t ht
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨prepend t V,?_,rfl⟩
  have hp : 0 ≤ t.r := Unsuspend.source_polynomial o (U 0) (U 1) t (hX _) (hX _) ht
  intro i
  have hi : (prepend t V) i ∈ List.ofFn (prepend t V) := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [prefix_list] at hi
  obtain e | h := List.mem_cons.mp hi
  · rw [e]
    exact hp
  · obtain ⟨e,he⟩ := List.mem_ofFn.mp h
    rw [← he]
    exact hX _

/-- The rank-(b+2) to rank-(b+1) piece of the actual source QT.
The original `insertQ` has positive pair entries; the unsuspended native B
has their NEGATIVES. There is no extra factorial or half here. -/
def logQT (o : Weight.Labels I) (b : ℕ) : ↥(logPart k I (2+b)) →ₗ[k] ↥(logPart k I (1+b)) :=
  ((((-1:k) • (insertQ (W:=2) (by decide) k o b)).comp (logPart k I (2+b)).subtype)).codRestrict
    (logPart k I (1+b)) (fun z => closed o b z.property)

theorem logQT_val (o : Weight.Labels I) (b : ℕ) (z : logPart k I (2+b)) :
    (logQT (k:=k) o b z).val = (-1:k) • (insertQ (W:=2) (by decide) k o b z.val) := rfl

#print axioms physical_insert
#print axioms logQT_val
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalSourceQ31
end
