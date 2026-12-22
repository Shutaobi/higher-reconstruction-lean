import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31

/-! Only the Hom coordinates of the other leg of the original κ graph.
The target is the Hom-lift of that very graph and its left label is still
the fixed residue singleton, not a newly chosen supported object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)

private abbrev originalResidueGraphLeftInput31 (S : Singularity k R) :=
  Table.single (S.supported.dg.atLabel (originalResidueInSupport31 S))

private abbrev originalResidueGraphLeftCochain31 (S : Singularity k R) :=
  S.supported.dg.hom (originalResidueInSupport31 S) (originalResidueInSupport31 S)

local notation "B" => originalResidueGraphLeftInput31 S
local notation "Cₖ" => originalResidueGraphLeftCochain31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

theorem originalResidueGraphLeftHom_same31 :
    (G).hom (.inl ()) (.inl ()) = Cₖ := rfl

def originalResidueGraphLeftHomLift31 : (liftTable (B)).Embedding (liftTable (G)) :=
  ⟨Sum.inl, (liftTable (B)).identity⟩

def originalResidueGraphLeftHomLiftTotal31 : Table.Walk.Total (originalResidueGraphLeftHomLift31 S) :=
  fun _ _ _ => Function.bijective_id

theorem originalResidueGraphLeftHomLift_push_up31 (n : ℤ) (a : (Cₖ).X n) :
    (originalResidueGraphLeftHomLift31 S).push () () n (componentEquiv (Cₖ) n a) =
      componentEquiv ((G).hom (.inl ()) (.inl ())) n
        ((Table.Graph.left (F)).push () () n a) := rfl

theorem originalResidueGraphLeftHomLift_push_down31 (n : ℤ) (a : (liftCochain (Cₖ)).X n) :
    (componentEquiv ((G).hom (.inl ()) (.inl ())) n).symm
        ((originalResidueGraphLeftHomLift31 S).push () () n a) =
      (Table.Graph.left (F)).push () () n ((componentEquiv (Cₖ) n).symm a) := rfl

#print axioms originalResidueGraphLeftHom_same31
#print axioms originalResidueGraphLeftHomLiftTotal31
#print axioms originalResidueGraphLeftHomLift_push_up31
#print axioms originalResidueGraphLeftHomLift_push_down31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
