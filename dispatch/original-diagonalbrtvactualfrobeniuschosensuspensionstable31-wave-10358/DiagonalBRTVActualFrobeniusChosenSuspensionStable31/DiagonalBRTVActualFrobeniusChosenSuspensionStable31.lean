import HigherReconstruction.DiagonalBRTVActualOrdinaryStableCMThetaRead31
import HigherReconstruction.DiagonalBRTVFiniteProjectiveFactorStableClassRead21

/-! Functorial suspension on morphism classes starts with the actual
chosen Frobenius rows. A lift and its quotient map exist; replacing
the ordinary arrow by any representative of the same stable class,
or replacing its middle lift, changes the quotient map only by a
factor through the same target free middle. No triangle is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ} {A B : CMObj R d}
variable (E : ActualFrobeniusProjectiveRow31 A) (H : ActualFrobeniusProjectiveRow31 B)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualFrobeniusChosenSuspension_liftExists31 (f : A.val.M →ₗ[R] B.val.M) :
    ∃ (u : E.J.val.M →ₗ[R] H.J.val.M) (v : E.S.val.M →ₗ[R] H.S.val.M),
      (∀ x, u (E.row.i x) = H.row.i (f x)) ∧
      (∀ y, v (E.row.p y) = H.row.p (u y)) := by
  letI : Module.Free R H.J.val.M := H.free
  letI : Module.Finite R H.J.val.M := H.J.val.finite
  letI : Module.Projective R H.J.val.M := inferInstance
  obtain ⟨u,hu₀⟩ := E.row.proj E.scalarExtends (H.row.i.comp f)
  have hu (x : A.val.M) : u (E.row.i x) = H.row.i (f x) := hu₀ x
  let w : E.J.val.M →ₗ[R] H.S.val.M := H.row.p.comp u
  have hz (x : A.val.M) : w (E.row.i x) = 0 :=
    (congrArg (fun z : H.J.val.M => H.row.p z) (hu x)).trans (H.row.zero (f x))
  obtain ⟨v,hv⟩ := E.row.descend w hz
  exact ⟨u,v,hu,hv⟩

theorem actualFrobeniusChosenSuspension_differenceFactor31
    (f g : A.val.M →ₗ[R] B.val.M) (u u' : E.J.val.M →ₗ[R] H.J.val.M)
    (v v' : E.S.val.M →ₗ[R] H.S.val.M)
    (hu : ∀ x, u (E.row.i x) = H.row.i (f x))
    (hu' : ∀ x, u' (E.row.i x) = H.row.i (g x))
    (hv : ∀ y, v (E.row.p y) = H.row.p (u y))
    (hv' : ∀ y, v' (E.row.p y) = H.row.p (u' y))
    (hfg : (nulls R A.val.M B.val.M).mkQ f = (nulls R A.val.M B.val.M).mkQ g) :
    ∃ t : E.S.val.M →ₗ[R] H.J.val.M, v-v' = H.row.p.comp t := by
  obtain ⟨l,hl⟩ := actualOrdinaryStableCM_nullFactorsThroughChosenFree31 E f g hfg
  let z : E.J.val.M →ₗ[R] H.J.val.M := (u-u') - H.row.i.comp l
  have hzero (x : A.val.M) : z (E.row.i x) = 0 := by
    have hx : l (E.row.i x) = f x - g x := (LinearMap.congr_fun hl x).symm
    change u (E.row.i x) - u' (E.row.i x) - H.row.i (l (E.row.i x)) = 0
    rw [hu x,hu' x,hx,map_sub,sub_self]
  obtain ⟨t,ht⟩ := E.row.descend z hzero
  refine ⟨t,LinearMap.ext fun y => ?_⟩
  obtain ⟨b,rfl⟩ := E.row.onto y
  change v (E.row.p b) - v' (E.row.p b) = H.row.p (t (E.row.p b))
  have hwrite : H.row.p (t (E.row.p b)) = H.row.p (z b) :=
    congrArg (fun x : H.J.val.M => H.row.p x) (ht b)
  calc
    _ = H.row.p (u b) - H.row.p (u' b) := congrArg₂ (fun x y : H.S.val.M => x-y) (hv b) (hv' b)
    _ = H.row.p (z b) := by
      change H.row.p (u b) - H.row.p (u' b) =
        H.row.p (u b - u' b - H.row.i (l b))
      rw [map_sub,map_sub,H.row.zero,sub_zero]
    _ = _ := hwrite.symm

theorem actualFrobeniusChosenSuspension_classEq31
    (f g : A.val.M →ₗ[R] B.val.M) (u u' : E.J.val.M →ₗ[R] H.J.val.M)
    (v v' : E.S.val.M →ₗ[R] H.S.val.M)
    (hu : ∀ x, u (E.row.i x) = H.row.i (f x))
    (hu' : ∀ x, u' (E.row.i x) = H.row.i (g x))
    (hv : ∀ y, v (E.row.p y) = H.row.p (u y))
    (hv' : ∀ y, v' (E.row.p y) = H.row.p (u' y))
    (hfg : (nulls R A.val.M B.val.M).mkQ f = (nulls R A.val.M B.val.M).mkQ g) :
    (nulls R E.S.val.M H.S.val.M).mkQ v = (nulls R E.S.val.M H.S.val.M).mkQ v' := by
  letI : Module.Free R H.J.val.M := H.free
  letI : Module.Finite R H.J.val.M := H.J.val.finite
  letI : Module.Projective R H.J.val.M := inferInstance
  obtain ⟨t,ht⟩ := actualFrobeniusChosenSuspension_differenceFactor31 E H f g u u' v v'
    hu hu' hv hv' hfg
  exact mkQ_eq_of_finiteProjectiveFactor21 v v' t H.row.p ht

#print axioms actualFrobeniusChosenSuspension_liftExists31
#print axioms actualFrobeniusChosenSuspension_differenceFactor31
#print axioms actualFrobeniusChosenSuspension_classEq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
