import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalk

/-! Actual right subword in the original residue graph, with its
literal reconstruction equality. A left vertex causes failure;
no homogeneous coefficient is tested for being zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

def originalResidueGraphRightSubword31 (X : S.supported.Obj) :
    (y : Unit ⊕ S.supported.Obj) → Table.Walk (G) (.inr X) y → Type (u+1)
  | .inl _, _ => PEmpty
  | .inr Y, W => { U : Table.Walk (D) X Y // U.map (J)=W }

def originalResidueGraphRightSubwordStep31 {X : S.supported.Obj}
    {y z : Unit ⊕ S.supported.Obj} {p : ℤ}
    (a : ((G).hom y z).X p) (W : Table.Walk (G) (.inr X) y)
    (R₀ : Option (originalResidueGraphRightSubword31 S X y W)) :
    Option (originalResidueGraphRightSubword31 S X z (Table.Walk.cons (p:=p) a W)) := by
  cases y with
  | inl i => exact none
  | inr Y =>
    cases z with
    | inl i => exact none
    | inr Z =>
      exact R₀.map (fun U =>
        ⟨Table.Walk.cons (L:=(D)) (p:=p) (show ((D).hom Y Z).X p from a) U.val,
          congrArg (fun v : Table.Walk (G) (.inr X) (.inr Y) => Table.Walk.cons (p:=p) a v)
            U.property⟩)

def originalResidueGraphFindRightSubword31 {X : S.supported.Obj}
    {y : Unit ⊕ S.supported.Obj} (W : Table.Walk (G) (.inr X) y) :
    Option (originalResidueGraphRightSubword31 S X y W) :=
  Table.Walk.rec (motive:=fun z v => Option (originalResidueGraphRightSubword31 S X z v))
    (some ⟨Table.Walk.nil (L:=(D)) X,rfl⟩)
    (fun a v ih => originalResidueGraphRightSubwordStep31 S a v ih) W

#print axioms originalResidueGraphRightSubwordStep31
#print axioms originalResidueGraphFindRightSubword31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
