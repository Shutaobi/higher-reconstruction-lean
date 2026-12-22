import HigherReconstruction.DiagonalSelectedGenerationField
import HigherReconstruction.DiagonalSelectedCohomWitness
import HigherReconstruction.DiagonalSelectedLayout
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation Characteristic.Unfold HHBarMap
open scoped Classical
universe u v w z q
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {B : Type z} {O : Type q} {N : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000

/-- Same two-object based shifted category, with the original chosen
  End(T) rows read off by incidence, not a free twist assuming T has no retracts. -/
structure ChosenGenerator (k : Type u) [Field k] (A : Type w) (B : Type z) (N : ℕ)
    {O : Type q} (H : Incidence A O) (t : O) where
  base : Ops k A
  source : Ops k B
  cells : TwoGeneration k A N
  arrow : List B → Letters k (HomLabel H t t)
  inverse : LinearInverse k B (HomLabel H t t)

namespace ChosenGenerator
variable {H : Incidence A O} {t : O} (D : ChosenGenerator k A B N H t)

def target : Ops k (HomLabel H t t) := atObject H t D.base

def change (f : k →+* h) : ChosenGenerator h A B N H t :=
  ⟨ops f D.base,ops f D.source,D.cells.change f,rows f D.arrow,D.inverse.change f⟩

theorem change_target (f : k →+* h) : (D.change f).target = ops f D.target :=
  (atObject_change H t D.base f).symm

variable (L : Layout O N) (forgetShift : O → O) (e : O)
  (g : A → ℤ) (a : B → ℤ)
local notation "bdeg" => (g ∘ (Subtype.val : HomLabel H t t → A))

/-- Only data already selected on the original field; all subsequent predicates
are on this very same comparison. End-square and grading are explicit,
rather than assuming output from a different chosen enhancement. -/
structure Valid : Prop where
  chosen : L.Chosen forgetShift e t
  incidence : L.Diagram H D.cells
  thick : D.cells.Valid D.base g (fun _ => 0)
  minimal : Minimal a D.source
  curved_zero : D.target [] = 0
  target_grade : ∀ w j, j ∈ (D.target w).support → bdeg j = degree bdeg w+1
  target_square : ∀ w, insertionBar bdeg D.target (insertionBar bdeg D.target (word w)) = 0
  arrow_zero : D.arrow [] = 0
  arrow_grade : ∀ w j, j ∈ (D.arrow w).support → bdeg j = degree a w
  chain : CoalChain a bdeg D.source D.target D.arrow
  inverse : D.inverse.Valid a bdeg (fun i => D.source [i]) (fun j => D.target [j]) (fun i => D.arrow [i])

theorem coherent (V : D.Valid L forgetShift e g a) (n : ℤ) : LevelQuasi a bdeg D.arrow D.target n :=
  LinearInverse.level V.inverse V.minimal.unary (fun i j hj => by simpa [degree] using V.arrow_grade [i] j hj) V.chain n

theorem change_valid (f : k →+* h) : (D.change f).Valid L forgetShift e g a ↔ D.Valid L forgetShift e g a := by
  have z {X : Type w} (x : Letters k X) : rowChange f X x = 0 ↔ x = 0 :=
    ⟨fun H => row_inj f (H.trans (map_zero _).symm),fun H => by rw [H,map_zero]⟩
  have sq (w : List (HomLabel H t t)) :
      insertionBar bdeg (D.change f).target (insertionBar bdeg (D.change f).target (word w)) = 0 ↔
        insertionBar bdeg D.target (insertionBar bdeg D.target (word w)) = 0 := by
    rw [change_target,← double]
    constructor
    · intro H
      exact word_inj f (H.trans (map_zero _).symm)
    · intro H
      rw [H,map_zero]
  constructor
  · intro V
    refine ⟨V.chosen,(L.diagram_change H D.cells f).mp V.incidence,(D.cells.change_valid f ..).mp V.thick,(minimal_iff f ..).mp V.minimal,
      (z _).mp ?_,?_,fun w => (sq w).mp (V.target_square w),(z _).mp V.arrow_zero,?_,?_,?_⟩
    · simpa only [change_target,ops] using V.curved_zero
    · intro w j hj
      apply V.target_grade
      rwa [change_target,ops,row_support]
    · intro w j hj
      apply V.arrow_grade
      change j ∈ (rowChange f (HomLabel H t t) (D.arrow w)).support
      rwa [row_support]
    · apply (coalChain_iff f).mp
      simpa only [change_target] using V.chain
    · apply (D.inverse.change_iff f ..).mp
      simpa only [change_target,ops,rows,linearRows] using V.inverse
  · intro V
    refine ⟨V.chosen,(L.diagram_change H D.cells f).mpr V.incidence,(D.cells.change_valid f ..).mpr V.thick,(minimal_iff f ..).mpr V.minimal,
      ?_,?_,fun w => (sq w).mpr (V.target_square w),(z _).mpr V.arrow_zero,?_,?_,?_⟩
    · rw [change_target]
      exact (z _).mpr V.curved_zero
    · intro w j hj
      apply V.target_grade
      rwa [change_target,ops,row_support] at hj
    · intro w j hj
      apply V.arrow_grade
      change j ∈ (rowChange f (HomLabel H t t) (D.arrow w)).support at hj
      rwa [row_support] at hj
    · rw [change_target]
      exact (coalChain_iff f).mpr V.chain
    · rw [change_target]
      exact (D.inverse.change_iff f ..).mpr V.inverse

theorem cover [Countable A] [Countable B] :
    Cover (fun L : Subfield k => ∃ D₀ : ChosenGenerator L A B N H t, D₀.change L.subtype = D) := by
  refine Cover.imp ((Cover.operations D.base).both ((Cover.operations D.source).both
    (D.cells.cover.both ((cover_arrows D.arrow).both D.inverse.cover)))) ?_
  rintro L ⟨⟨q,hq⟩,⟨r,hr⟩,⟨C,hC⟩,⟨c,hc⟩,⟨I,hI⟩⟩
  refine ⟨⟨q,r,C,c,I⟩,?_⟩
  cases D
  simp only [change,hq,hr,hC,hc,hI]

theorem descend [Countable A] [Countable B] (cert : D.Valid L forgetShift e g a) (embedding : Universal k h) :
    ∃ k₀ : Subfield k, Countable k₀ ∧ ∃ (D₀ : ChosenGenerator k₀ A B N H t) (f : k₀ →+* h),
      D₀.change k₀.subtype = D ∧ D₀.Valid L forgetShift e g a ∧
        (D₀.change f).Valid L forgetShift e g a ∧ ∀ n,
          LevelQuasi a bdeg (D₀.change f).arrow (D₀.change f).target n := by
  obtain ⟨k₀,h₀,D₀,hD⟩ := D.cover.get
  have Hd := (D₀.change_valid L forgetShift e g a k₀.subtype).mp (hD.symm ▸ cert)
  obtain ⟨f⟩ := embedding k₀ h₀
  have V := (D₀.change_valid L forgetShift e g a f).mpr Hd
  exact ⟨k₀,h₀,D₀,f,hD,Hd,V,fun n => coherent _ _ _ _ _ _ V n⟩

#print axioms coherent
#print axioms change_valid
#print axioms cover
#print axioms descend
end ChosenGenerator
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
