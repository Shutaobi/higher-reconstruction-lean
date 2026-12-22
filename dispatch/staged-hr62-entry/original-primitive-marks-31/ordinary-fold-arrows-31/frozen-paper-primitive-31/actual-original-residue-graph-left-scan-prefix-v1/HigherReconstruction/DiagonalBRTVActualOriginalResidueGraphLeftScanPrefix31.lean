import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftHomLift31
import HigherReconstruction.DiagonalWalkTableHomLiftSlots31

/-! The original moving prefix, advanced by the actual left κ letter.
Keep the exact lowered grade used by scan_cons. No face or differential
law for an entire mixed word is assumed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X : S.supported.Obj} {p r n : ℤ}

private abbrev originalResiduePrefixSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResiduePrefixSupport31 S
local notation "κ" => originalResidueInSupport31 S
local notation "G" => originalResidueGraph31 S

private abbrev originalResidueLeftPrefixLetter31 (p : ℤ) (a : ((D₀).hom (κ) (κ)).X p) :=
  (originalResidueGraphLeftHomLift31 S).push () () p (componentEquiv ((D₀).hom (κ) (κ)) p a)

theorem originalResidueLeftDownPrefix_append31
    (v : Table.Walk (liftTable (G)) (.inl ()) (.inl ()))
    (a : ((D₀).hom (κ) (κ)).X p) :
    homLiftWalkDown31 (G) (v.append (.cons (originalResidueLeftPrefixLetter31 S p a) (.nil (.inl ())))) =
      (homLiftWalkDown31 (G) v).append (.cons a (.nil (.inl ()))) := by
  let aLift := originalResidueLeftPrefixLetter31 S p a
  have ha : (componentEquiv ((G).hom (.inl ()) (.inl ())) p).symm aLift = a :=
    (originalResidueGraphLeftHomLift_push_down31 S p (componentEquiv ((D₀).hom (κ) (κ)) p a)).trans (by rfl)
  let vu : Table.Walk (liftTable (G)) (.inl ()) (.inl ()) := .cons aLift (.nil (.inl ()))
  have hv : homLiftWalkDown31 (G) vu = Table.Walk.cons a (.nil (.inl ())) :=
    (homLiftWalkDown_cons31 (G) aLift (.nil (.inl ()))).trans
      (congrArg (fun b : ((G).hom (.inl ()) (.inl ())).X p =>
        Table.Walk.cons b (Table.Walk.nil (L:=(G)) (.inl ()))) ha)
  exact (homLiftWalkDown_append31 (G) v vu).trans
    (congrArg (fun w => (homLiftWalkDown31 (G) v).append w) hv)

theorem originalResidueLeftDownPrefix_nextDegree31
    (v : Table.Walk (liftTable (G)) (.inl ()) (.inl ()))
    (w : Table.Walk (liftTable (G)) (.inr X) (.inl ()))
    (a : ((D₀).hom (κ) (κ)).X p) (h : v.deg+(p-1+w.deg)+r+1=n) :
    ((homLiftWalkDown31 (G) v).append (.cons a (.nil (.inl ())))).deg +
      (homLiftWalkDown31 (G) w).deg+r+1=n := by
  simp only [deg_append,deg_cons,deg_nil,homLiftWalkDown_deg31]
  omega

#print axioms originalResidueLeftDownPrefix_append31
#print axioms originalResidueLeftDownPrefix_nextDegree31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
