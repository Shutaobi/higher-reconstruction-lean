import HigherReconstruction.PaperJoins.Sec085Keller410GenuineRelativeRegularModelLift
import HigherReconstruction.DiagonalPeriodMatch
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31

/-! Actual H⁰ Karoubi completeness passes to a full old thick
subcategory of the genuine dg model. This uses the original ambient
splitting of the very same idempotent, not an assumption on the
essential image of a selected full subcategory. Its split object's
membership follows from the exact old H⁰ graded read and the thick
retract condition. The H⁰ arrows themselves remain unchanged. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open CategoryTheory
universe u v
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1450000
variable {k : Type u} [Field k] {O : Type v}
variable {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
variable (B : DG k C) (P : O → Prop)

theorem actualFullOldThickKaroubiFromAmbient85
    (thick : C.Thick P)
    (kar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 B.chain.table)) :
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 (B.full P).chain.table) := by
  intro X p hp
  let Y := X.val.val
  let Y₀ : Table.OriginalHZeroObj31 B.chain.table := ⟨Y⟩
  let p₀ : Y₀ ⟶ Y₀ := p
  have hp₀ : p₀ ≫ p₀ = p₀ := hp
  obtain ⟨A,i,r,hi,hr⟩ := kar Y₀ p₀ hp₀
  have hi₀ : B.chain.table.comp (zero_add (0:ℤ)) r i = B.chain.table.ident A.val := hi
  let a := B.zeroClass A.val Y i
  let b := B.zeroClass Y A.val r
  have e : C.mul a.val b.val = C.one A.val := by
    calc
      _ = (B.zeroClass A.val A.val (B.chain.table.comp (zero_add (0:ℤ)) r i)).val :=
        (B.composeClass r i).symm
      _ = _ := (congrArg (fun z => (B.zeroClass A.val A.val z).val) hi₀).trans (B.unitClass A.val)
  have mem : P A.val := thick.split a.property
    (by simpa only [neg_zero] using b.property) e X.val.property
  refine ⟨⟨⟨A.val,mem⟩⟩,i,r,hi,hr⟩

#print axioms actualFullOldThickKaroubiFromAmbient85
end HigherReconstruction.Periodic.Cat.DG
end
