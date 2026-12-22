import HigherReconstruction.PeifferCountField
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! # Counting power-series columns and finite-support rows -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K]
variable {I : Type w}

theorem series_injective (ι : k →+* K) :
    Function.Injective (MvPowerSeries.map (σ := I) ι) := by
  intro x y h
  apply MvPowerSeries.ext
  intro d
  exact ι.injective (congrArg (coeff d) h)

theorem lift_rows {X Y : Type*} [Zero X] [Zero Y] (f : X → Y)
    (hz : f 0 = 0) (hf : Function.Injective f) (x : I →₀ Y)
    (h : ∀ i, ∃ y, f y = x i) : ∃ y, Finsupp.mapRange f hz y = x := by
  classical
  choose y hy using h
  let z := Finsupp.onFinset x.support y (fun i hi => by
    rw [Finsupp.mem_support_iff,← hy i,← hz]
    exact fun hh => hi (hf hh))
  exact ⟨z,Finsupp.ext fun i => hy i⟩

namespace Cover
variable {P : (L : Subfield k) → Prop}

theorem together {X : Type*} [Countable X] {Y : Subfield k → X → Type*}
    {Q : ∀ (L : Subfield k) (x : X), Y L x → Prop}
    (h : ∀ x, Cover (fun L : Subfield k => ∃ y, Q L x y)) :
    Cover (fun L : Subfield k => ∃ y : ∀ x, Y L x, ∀ x, Q L x (y x)) := by
  refine imp (all (P := fun x L => ∃ y, Q L x y) h) ?_
  intro L hL
  exact Classical.axiomOfChoice hL

theorem scalar (x : k) : Cover (fun L : Subfield k => ∃ y, L.subtype y = x) :=
  (value x).imp fun _ h => ⟨⟨x,h⟩,rfl⟩

theorem series [Finite I] (x : MvPowerSeries I k) :
    Cover (fun L : Subfield k => ∃ y, MvPowerSeries.map L.subtype y = x) := by
  have inj : Function.Injective (fun f : I →₀ ℕ => (f : I → ℕ)) :=
    fun _ _ h => Finsupp.ext (congrFun h)
  letI : Countable (I →₀ ℕ) := inj.countable
  refine imp (all (P := fun d L => coeff d x ∈ L) (fun _ => value _)) ?_
  intro L hL
  exact ⟨fun d => ⟨coeff d x,hL d⟩,MvPowerSeries.ext fun _ => rfl⟩

theorem rows [Countable I] (x : I →₀ k) :
    Cover (fun L : Subfield k => ∃ y, Finsupp.mapRange L.subtype (map_zero L.subtype) y = x) := by
  refine imp (all (P := fun i (L : Subfield k) => ∃ y, L.subtype y = x i)
    (fun i => scalar (x i))) ?_
  intro L
  exact lift_rows L.subtype (map_zero _) L.subtype.injective x

#print axioms series
#print axioms rows
end Cover
end HigherReconstruction.ContactDescent.Small

