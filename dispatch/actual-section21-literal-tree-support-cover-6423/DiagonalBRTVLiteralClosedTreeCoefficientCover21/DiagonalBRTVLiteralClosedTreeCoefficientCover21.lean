import HigherReconstruction.DiagonalBRTVLiteralFiniteClosedMatrixTree21
import HigherReconstruction.PeifferCountRectangularMatrix21

/-! Uniform coefficient support on the already given native tree.
Only original matrices are collected; no descended branch, change
of a closed representative, or comparison between charts is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v w z
variable {k : Type u} [Field k] {I : Type v} {F : MvPowerSeries I k}

private abbrev treeCoeffCoverTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "L₀" => treeCoeffCoverTable21 k F
local notation "OldTree" => LiteralFiniteClosedMatrixTree21 ψ

abbrev LiteralTreeMatrixHasCoefficients21 {A : Type w} {B : Type z}
    (L : Subfield k) (M : Matrix A B (MvPowerSeries I k)) : Prop :=
  ∃ N : Matrix A B (MvPowerSeries I L), N.map (MvPowerSeries.map L.subtype) = M

inductive LiteralClosedTreeCoefficientSupport21 (L : Subfield k) (K : Label F) :
    {Z : Label F} → OldTree K Z → Prop
  | seed (hd : LiteralTreeMatrixHasCoefficients21 L K.down.D) :
      LiteralClosedTreeCoefficientSupport21 L K FiniteWitnessTree21.seed
  | retract {X Y : Label F} (q : (L₀).FiniteClosedRetractNode21 X Y)
      (t : OldTree K Y) (child : LiteralClosedTreeCoefficientSupport21 L K t)
      (hd : LiteralTreeMatrixHasCoefficients21 L X.down.D)
      (hi : LiteralTreeMatrixHasCoefficients21 L
        (raw ψ (q:=X) (r:=Y) (n:=q.1) q.2.inc.val))
      (hp : LiteralTreeMatrixHasCoefficients21 L
        (raw ψ (q:=Y) (r:=X) (n:=(-q.1)) q.2.proj.val))
      (hh : LiteralTreeMatrixHasCoefficients21 L
        (raw ψ (q:=X) (r:=X) (n:=(-1)) q.2.homotopy)) :
      LiteralClosedTreeCoefficientSupport21 L K (FiniteWitnessTree21.retract q t)
  | standardCone {X Y : Label F} (c : (L₀).ZMap X Y 0)
      (left : OldTree K X) (right : OldTree K Y)
      (hleft : LiteralClosedTreeCoefficientSupport21 L K left)
      (hright : LiteralClosedTreeCoefficientSupport21 L K right)
      (hc : LiteralTreeMatrixHasCoefficients21 L (literalClosedMatrix21 ψ c))
      (hd : LiteralTreeMatrixHasCoefficients21 L (literalStandardConeOfClosed21 ψ c).down.D) :
      LiteralClosedTreeCoefficientSupport21 L K (FiniteWitnessTree21.standardCone c left right)

theorem literalClosedTree_coefficientCover21 [Finite I] {K Z : Label F} (t : OldTree K Z) :
    Cover (fun L : Subfield k => LiteralClosedTreeCoefficientSupport21 L K t) := by
  induction t with
  | seed =>
    exact (Cover.rectangularMatrix21 K.down.D).imp (fun _ hd => .seed hd)
  | @retract X Y q t ih =>
    have hd := Cover.rectangularMatrix21 X.down.D
    have hi := Cover.rectangularMatrix21 (raw ψ (q:=X) (r:=Y) (n:=q.1) q.2.inc.val)
    have hp := Cover.rectangularMatrix21 (raw ψ (q:=Y) (r:=X) (n:=(-q.1)) q.2.proj.val)
    have hh := Cover.rectangularMatrix21 (raw ψ (q:=X) (r:=X) (n:=(-1)) q.2.homotopy)
    exact ((((ih.both hd).both hi).both hp).both hh).imp
      (fun _ ⟨⟨⟨⟨ht,hd⟩,hi⟩,hp⟩,hh⟩ => .retract q t ht hd hi hp hh)
  | standardCone c left right ihl ihr =>
    have hc := Cover.rectangularMatrix21 (literalClosedMatrix21 ψ c)
    have hd := Cover.rectangularMatrix21 (literalStandardConeOfClosed21 ψ c).down.D
    exact (((ihl.both ihr).both hc).both hd).imp
      (fun _ ⟨⟨⟨hl,hr⟩,hc⟩,hd⟩ => .standardCone c left right hl hr hc hd)

theorem literalClosedTree_commonCountableCoefficients21 [Finite I] {K Z : Label F}
    (t : OldTree K Z) (Lpre : Subfield k) [Countable Lpre] :
    ∃ L : Subfield k, Countable L ∧ Lpre ≤ L ∧
      (∃ f : MvPowerSeries I L, MvPowerSeries.map L.subtype f = F) ∧
      LiteralClosedTreeCoefficientSupport21 L K t := by
  have old : Cover (fun L : Subfield k => ∀ a : Lpre, (a : k) ∈ L) :=
    Cover.all (P:=fun (a : Lpre) (L : Subfield k) => (a : k) ∈ L) (fun a => Cover.value (a : k))
  obtain ⟨L,hL,⟨⟨hF,ht⟩,hOld⟩⟩ :=
    (((Cover.series F).both (literalClosedTree_coefficientCover21 t)).both old).get
  have le : Lpre ≤ L := by
    intro a ha
    exact hOld ⟨a,ha⟩
  exact ⟨L,hL,le,hF,ht⟩

#print axioms LiteralClosedTreeCoefficientSupport21
#print axioms literalClosedTree_coefficientCover21
#print axioms literalClosedTree_commonCountableCoefficients21
end HigherReconstruction.PointRecovery.Morita.Z2
end
