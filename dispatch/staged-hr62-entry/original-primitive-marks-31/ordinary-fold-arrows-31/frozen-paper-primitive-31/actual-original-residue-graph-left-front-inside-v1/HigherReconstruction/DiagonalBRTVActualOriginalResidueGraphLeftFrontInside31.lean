import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftSignedLetter31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31
import HigherReconstruction.DiagonalWalkTableHomLiftInsideFace31

/-! Two further signed faces of the same original left κ action.
The front postcomposes the mixed coefficient by the old κ letter;
the inside differentiates that literal letter on the same κ end. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31 DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X : S.supported.Obj} {p r n : ℤ}

private abbrev originalResidueFrontInsideSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueFrontInsideSupport31 S
local notation "κ" => originalResidueInSupport31 S
local notation "G" => originalResidueGraph31 S

private abbrev originalResidueFrontInsideLetter31 (p : ℤ) (a : ((D₀).hom (κ) (κ)).X p) :=
  (originalResidueGraphLeftHomLift31 S).push () () p (componentEquiv ((D₀).hom (κ) (κ)) p a)

theorem originalResidueLeftMixedFront_up31 (f : multilinearTerms31 (G) r)
    (v : Table.Walk (liftTable (G)) (.inr X) (.inl ()))
    (a : ((D₀).hom (κ) (κ)).X p) (h : p-1+v.deg+r+1=n) :
    front (n:=n) (rawCoeff31 (homLiftActualWalkCochain31 (G) f).val)
        (.cons (originalResidueFrontInsideLetter31 S p a) v) h =
      componentEquiv ((D₀).hom X (κ)) n
        (twist (r*(p-1))
          ((D₀).m (show p+(v.deg+r)=n by omega) a
            (rawCoeff31 f.val (homLiftWalkDown31 (G) v)
              (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 (G) v))))) := by
  let b : ((D₀).hom X (κ)).X (v.deg+r) :=
    rawCoeff31 f.val (homLiftWalkDown31 (G) v)
      (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 (G) v))
  have hb : rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val) v rfl =
      componentEquiv ((D₀).hom X (κ)) (v.deg+r) b :=
    congrArg (fun g : TermsAt (liftTable (G)) r => g v rfl) (homLiftActualWalkCochain_coeff31 (G) f)
  have e : p+(v.deg+r)=n := by omega
  rw [front_cons,hb]
  change twist (r*(p-1)) ((liftTable (G)).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) e
      ((originalResidueGraphLeftHomLift31 S).push () () p (componentEquiv ((D₀).hom (κ) (κ)) p a))
      (componentEquiv ((D₀).hom X (κ)) (v.deg+r) b)) =
    componentEquiv ((D₀).hom X (κ)) n (twist (r*(p-1)) ((D₀).m e a b))
  rw [originalResidueGraphLeftMixedLetterUp31 S (X:=X) e a b,homLiftComponent_twist31]

theorem originalResidueLeftMixedInside_up31 (f : multilinearTerms31 (G) r)
    (v : Table.Walk (liftTable (G)) (.inl ()) (.inl ()))
    (w : Table.Walk (liftTable (G)) (.inr X) (.inl ()))
    (a : ((D₀).hom (κ) (κ)).X p) (h : v.deg+(p-1+w.deg)+r+1=n) :
    inside (n:=n) (rawCoeff31 (homLiftActualWalkCochain31 (G) f).val)
        v (originalResidueFrontInsideLetter31 S p a) w h =
      componentEquiv ((D₀).hom X (κ)) n
        (-twist ((homLiftWalkDown31 (G) v).deg+r)
          (Slot (rawCoeff31 f.val) (homLiftWalkDown31 (G) v) (homLiftWalkDown31 (G) w)
            (p:=p+1) (n:=n) (by simp only [homLiftWalkDown_deg31]; omega)
            (((D₀).hom (κ) (κ)).d p a))) := by
  have ha : (componentEquiv ((G).hom (.inl ()) (.inl ())) p).symm
      (originalResidueFrontInsideLetter31 S p a) = a :=
    (originalResidueGraphLeftHomLift_push_down31 S p (componentEquiv ((D₀).hom (κ) (κ)) p a)).trans (by rfl)
  rw [homLiftActualWalkCochain_coeff31,homLiftTermsUp_inside31,ha]
  have h₀ : (homLiftWalkDown31 (G) v).deg+(p-1+(homLiftWalkDown31 (G) w).deg)+r+1=n := by
    simpa only [homLiftWalkDown_deg31] using h
  change componentEquiv ((D₀).hom X (κ)) n
    (inside (rawCoeff31 f.val) (homLiftWalkDown31 (G) v) a (homLiftWalkDown31 (G) w) h₀) = _
  rfl

#print axioms originalResidueLeftMixedFront_up31
#print axioms originalResidueLeftMixedInside_up31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
