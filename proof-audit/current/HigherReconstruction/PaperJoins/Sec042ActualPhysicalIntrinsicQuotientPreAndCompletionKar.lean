import HigherReconstruction.PaperJoins.Sec042ActualPhysicalIntrinsicQuotientPre
import HigherReconstruction.DiagonalPeriodMatch
/-! Actual old H-zero splitting becomes literal idempotent splitting on the very same graded Hom table. Bijectivity follows from the chain-to-quotient comparison and cohomology read, avoiding projection of the expanded cochain LinearEquiv. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open DiagonalClasses (onH)
open TableHomLift31
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u v
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1600000
variable {k : Type u} [Field k]

/-! Compose actual quotient comparison and cohomology read in bare
function types. No typeclass search on the expanded table Hom is
needed merely to use injectivity or surjectivity. -/
private theorem actualHZeroRawBijective42
    {O : Type v} {C : HigherReconstruction.Periodic.Cat.{u} O}
    [Enriched k C] (A : DG k C) (X Y : O) :
    Function.Bijective (fun z : A.chain.table.Hom X Y 0 => A.zeroClass X Y z) := by
  change Function.Bijective
    (fun z : A.chain.table.Hom X Y 0 => A.cohom X Y 0 (A.chain.changeH X Y 0 z))
  exact (A.cohom X Y 0).bijective.comp (A.chain.changeH_bij X Y 0)

private theorem actualOldCompleteGivesTableKarClosed42
    {O : Type v} {C : HigherReconstruction.Periodic.Cat.{u} O}
    [Enriched k C] (A : DG k C) (complete : C.Complete) :
    Table.Karoubi.closed A.chain.table := by
  intro X p hp
  let q := (A.zeroClass X X) p
  have h₁ : A.chain.table.comp (zero_add (0:ℤ)) p p = p := hp
  have idem : C.mul q.val q.val = q.val := by
    have h₂ := congrArg (fun z => (A.zeroClass X X z).val) h₁
    change (A.zeroClass X X
      (A.chain.table.comp (zero_add (0:ℤ)) p p)).val = q.val at h₂
    rw [A.composeClass] at h₂
    exact h₂
  obtain ⟨Y,i,r,hi,hr,left,right⟩ := complete q.val q.property idem
  obtain ⟨f,hf₀⟩ := (actualHZeroRawBijective42 A Y X).surjective ⟨i,hi⟩
  obtain ⟨g,hg₀⟩ := (actualHZeroRawBijective42 A X Y).surjective ⟨r,hr⟩
  have hf : (A.zeroClass Y X f).val = i := congrArg Subtype.val hf₀
  have hg : (A.zeroClass X Y g).val = r := congrArg Subtype.val hg₀
  refine ⟨Y,f,g,?_,?_⟩
  · apply (actualHZeroRawBijective42 A Y Y).injective
    apply Subtype.ext
    change (A.zeroClass Y Y (A.chain.table.comp (zero_add (0:ℤ)) g f)).val =
      (A.zeroClass Y Y (A.chain.table.ident Y)).val
    rw [A.composeClass,A.unitClass,hf,hg]
    exact left
  · apply (actualHZeroRawBijective42 A X X).injective
    apply Subtype.ext
    change (A.zeroClass X X (A.chain.table.comp (zero_add (0:ℤ)) f g)).val = q.val
    rw [A.composeClass,hg,hf]
    exact right

theorem actualOldCompleteGivesGenuineHZeroKar42
    {O : Type v} {C : HigherReconstruction.Periodic.Cat.{u} O}
    [Enriched k C] (A : DG k C) (complete : C.Complete) :
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 A.chain.table) := by
  intro X p hp
  obtain ⟨Y,i,r,hi,hr⟩ := actualOldCompleteGivesTableKarClosed42 A complete X.val p hp
  exact ⟨⟨Y⟩,i,r,hi,hr⟩

#print axioms actualOldCompleteGivesGenuineHZeroKar42
end HigherReconstruction.Periodic.Cat.DG
end
