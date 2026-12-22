import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalk

/-! The structural all-right flag on the actual original walk.
It depends only on the successive object labels and composes
under the literal native append, so a fixed slot cannot change it. -/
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

def originalResidueGraphRightVertexFlag31 : Unit ⊕ S.supported.Obj → Bool
  | .inl _ => false
  | .inr _ => true

def originalResidueGraphRightWordFlag31
    {x y : Unit ⊕ S.supported.Obj} (W : Table.Walk (G) x y) : Bool :=
  Table.Walk.rec (motive:=fun _ _ => Bool) (originalResidueGraphRightVertexFlag31 S x)
    (fun {_ z _} _ _ b => originalResidueGraphRightVertexFlag31 S z && b) W

theorem originalResidueGraphRightWordFlag_nil31 (x : Unit ⊕ S.supported.Obj) :
    originalResidueGraphRightWordFlag31 S (Table.Walk.nil (L:=(G)) x) =
      originalResidueGraphRightVertexFlag31 S x := rfl

theorem originalResidueGraphRightWordFlag_cons31 {x y z : Unit ⊕ S.supported.Obj} {p : ℤ}
    (a : ((G).hom y z).X p) (U : Table.Walk (G) x y) :
    originalResidueGraphRightWordFlag31 S (Table.Walk.cons (p:=p) a U) =
      (originalResidueGraphRightVertexFlag31 S z && originalResidueGraphRightWordFlag31 S U) := rfl

theorem originalResidueGraphRightWordFlag_end_left31 {x : Unit ⊕ S.supported.Obj} {i : Unit}
    (U : Table.Walk (G) x (.inl i)) : originalResidueGraphRightWordFlag31 S U = false := by
  cases U <;> rfl

theorem originalResidueGraphRightWordFlag_append31 {x y z : Unit ⊕ S.supported.Obj}
    (V : Table.Walk (G) y z) (U : Table.Walk (G) x y) :
    originalResidueGraphRightWordFlag31 S (V.append U) =
      (originalResidueGraphRightWordFlag31 S V && originalResidueGraphRightWordFlag31 S U) := by
  induction V with
  | nil =>
    cases y with
    | inl i =>
      exact (originalResidueGraphRightWordFlag_end_left31 S U).trans
        (show false = (false && originalResidueGraphRightWordFlag31 S U) from rfl)
    | inr Y => rfl
  | cons a V ih =>
    rw [append_cons,originalResidueGraphRightWordFlag_cons31,ih,
      originalResidueGraphRightWordFlag_cons31,Bool.and_assoc]

#print axioms originalResidueGraphRightWordFlag_cons31
#print axioms originalResidueGraphRightWordFlag_end_left31
#print axioms originalResidueGraphRightWordFlag_append31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
