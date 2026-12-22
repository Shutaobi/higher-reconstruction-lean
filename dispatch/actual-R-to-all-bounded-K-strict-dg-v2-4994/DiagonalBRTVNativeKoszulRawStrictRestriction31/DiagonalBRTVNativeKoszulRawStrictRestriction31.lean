import HigherReconstruction.DiagonalBRTVNativeKoszulRawGradeRestriction31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroTable31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! A genuine all-grade strict dg map on the actual R word's zero
table, hitting the same strict K object and operator under π. Only
the Hom universe is lifted. No localization or quasi claim here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open DiagonalTower (Chain)
open TableHomLift31 (liftTable liftCochain)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (K : BoundedCoh R → Prop)
set_option maxRecDepth 4700

def nativeKoszulRestrictionZeroLinear31 (A B : BoundedCoh R) (q : ℤ) :
    (nativeBoundedZeroCochain31 k K A B).X q →ₗ[k]
      (liftCochain ((actualKoszulCohsTable31 F).hom
        (nativeKoszulObj31 s A) (nativeKoszulObj31 s B))).X q where
  toFun f := ULift.up (nativeKoszulRestrictionGraded31 s q f.down)
  map_add' f g := by
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro a
    rfl
  map_smul' t f := by
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro a
    change (algebraMap k R t) • f.down i a =
      s.π (algebraMap k (P k I) t) • f.down i a
    exact (congrArg (fun z : R => z • f.down i a) (s.π.commutes t)).symm

def nativeKoszulRestrictionZeroChain31 (A B : BoundedCoh R) :
    Chain (nativeBoundedZeroCochain31 k K A B)
      (liftCochain ((actualKoszulCohsTable31 F).hom
        (nativeKoszulObj31 s A) (nativeKoszulObj31 s B))) where
  app := nativeKoszulRestrictionZeroLinear31 s K A B
  comm q f := congrArg ULift.up (nativeKoszulRestrictionGraded_d31 s q f.down)

def nativeKoszulRestrictionZeroStrict31 :
    Table.StrictConeFunctor31 (nativeBoundedZeroTable31 k K)
      (liftTable (actualKoszulCohsTable31 F)) (nativeKoszulObj31 s) where
  map := nativeKoszulRestrictionZeroChain31 s K
  unit A := congrArg ULift.up (nativeKoszulRestrictionGraded_id31 s A)
  comp := by
    intro A B C p q n e f g
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    apply ULift.ext
    change nativeKoszulRestrictionGraded31 s n
      (nativeZeroMul31 k K e (ULift.up f) (ULift.up g)).down =
        (actualKoszulCohsTable31 F).m e
          (nativeKoszulRestrictionGraded31 s p f) (nativeKoszulRestrictionGraded31 s q g)
    rw [nativeZeroMul_read31]
    exact nativeKoszulRestrictionGraded_comp31 s e f g

theorem nativeKoszulRestrictionZeroStrict_apply31
    {A B : BoundedCoh R} (q : ℤ) (f : Homogeneous A B q)
    (i : ℤ) (x : A.cochain.X i) :
    (((nativeKoszulRestrictionZeroStrict31 s K).map A B).app q (ULift.up f)).down.val i x = f i x :=
  restrictNativeHomogeneous_apply31 s f i x

#print axioms nativeKoszulRestrictionZeroLinear31
#print axioms nativeKoszulRestrictionZeroChain31
#print axioms nativeKoszulRestrictionZeroStrict31
#print axioms nativeKoszulRestrictionZeroStrict_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
