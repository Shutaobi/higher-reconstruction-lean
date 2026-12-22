import HigherReconstruction.JJCanonical
import HigherReconstruction.JKCharacter

/-!
# §7.4 VdB's original model is required only at the unique actual two-block augmentation
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

open FiniteQuotient.Recognition PCDual.GZ.AdicRadical
local notation "a₀" => oneBlock R M
local notation "e₀" => endMark (N:=fun _ : Unit => M) a₀
variable {k : Type} [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]
  (nf : IsEmpty (Corner R M)) (hres : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (p : Character k ((C R M).A k))

open PCDual.GZ.Jacobi

variable [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
  (roots : HHPrimitive.Block.RootCondition k)

/-- The only original model required. In the listed case the quantified
augmentation exists and is unique; equivalence below precludes vacuity
or an implicit stronger assumption. -/
def Provides (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M]
    (r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))) : Prop :=
  ∀ D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (oneBlock R M),
    HasMarkedModel (N:=fun _ : Unit => M) (oneBlock R M) r D

theorem provides_iff :
    Provides M hres ↔ HasMarkedModel (N:=fun _ : Unit => M) a₀ hres
      (augmented nf hres p roots) := by
  refine ⟨fun h => h _,fun h D => ?_⟩
  rw [unique nf hres p D (augmented nf hres p roots)]
  exact h

include nf roots in
theorem prescribed [CharZero k] (listed : Single.Listed k (Stable R M)) :
    ∃ D : EndAugmented (k:=k) (N:=fun _ : Unit => M) a₀,
      (∀ D', D' = D) ∧ (Provides M hres ↔ HasMarkedModel (N:=fun _ : Unit => M) a₀ hres D) := by
  obtain ⟨b⟩ := listed_character listed
  let q := b.along (actual (T:=R) (M:=M) k).symm
  exact ⟨augmented nf hres q roots,fun _ => unique nf hres q _ _,provides_iff nf hres q roots⟩

include nf roots in
theorem original [CharZero k] (listed : Single.Listed k (Stable R M))
    (h : Provides M hres) : HasLiteralPresentation M hres := by
  obtain ⟨D,_,e⟩ := prescribed nf hres roots listed
  exact HasMarkedModel.literal (N:=fun _ : Unit => M) a₀ hres (e.mp h)

#print axioms Provides
#print axioms provides_iff
#print axioms prescribed
#print axioms original
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

