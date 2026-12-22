import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftHomLift31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31
import HigherReconstruction.DiagonalWalkTableHomLiftCollapseFace31
import HigherReconstruction.DiagonalWalkTableHomLiftFinalFace31

/-! Two actual mixed faces with the old κ on the left. At a collapse
the literal κ letter is applied after the mixed letter; at a final
face the left cochain value is applied after that mixed letter.
Neither formula uses the moving-prefix scan or a right comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31 DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y : S.supported.Obj} {p q r n : ℤ}

private abbrev originalResidueMixedFaceSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueMixedFaceSupport31 S
local notation "κ" => originalResidueInSupport31 S
local notation "G" => originalResidueGraph31 S

private abbrev originalResidueLeftFaceLetter31 (p : ℤ) (a : ((D₀).hom (κ) (κ)).X p) :=
  (originalResidueGraphLeftHomLift31 S).push () () p (componentEquiv ((D₀).hom (κ) (κ)) p a)

theorem originalResidueLeftMixedCollapse_up31 (f : multilinearTerms31 (G) r)
    (v : Table.Walk (liftTable (G)) (.inl ()) (.inl ()))
    (w : Table.Walk (liftTable (G)) (.inr X) (.inr Y))
    (a : ((D₀).hom (κ) (κ)).X p) (b : ((D₀).hom Y (κ)).X q)
    (h : v.deg+(p-1+(q-1+w.deg))+r+1=n) :
    collapse (n:=n) (rawCoeff31 (homLiftActualWalkCochain31 (G) f).val)
        v (originalResidueLeftFaceLetter31 S p a) (componentEquiv ((D₀).hom Y (κ)) q b) w h =
      componentEquiv ((D₀).hom X (κ)) n
        (twist ((homLiftWalkDown31 (G) v).deg+r+(p-1))
          (Slot (rawCoeff31 f.val) (homLiftWalkDown31 (G) v) (homLiftWalkDown31 (G) w)
            (p:=p+q) (n:=n)
            (by simp only [homLiftWalkDown_deg31]; omega) ((D₀).m rfl a b))) := by
  have ha : (componentEquiv ((G).hom (.inl ()) (.inl ())) p).symm
      (originalResidueLeftFaceLetter31 S p a) = a :=
    (originalResidueGraphLeftHomLift_push_down31 S p (componentEquiv ((D₀).hom (κ) (κ)) p a)).trans (by rfl)
  rw [homLiftActualWalkCochain_coeff31,homLiftTermsUp_collapse31,ha]
  have h₀ : (homLiftWalkDown31 (G) v).deg+(p-1+(q-1+(homLiftWalkDown31 (G) w).deg))+r+1=n := by
    simpa only [homLiftWalkDown_deg31] using h
  change componentEquiv ((D₀).hom X (κ)) n
    (collapse (rawCoeff31 f.val) (homLiftWalkDown31 (G) v) a b (homLiftWalkDown31 (G) w) h₀) = _
  unfold collapse
  rw [originalResidueGraph_targetAction31 S]

theorem originalResidueLeftMixedFinal_up31 (f : multilinearTerms31 (G) r)
    (v : Table.Walk (liftTable (G)) (.inl ()) (.inl ()))
    (b : ((D₀).hom X (κ)).X q) (h : v.deg+(q-1+0)+r+1=n) :
    finalFace (n:=n) (rawCoeff31 (homLiftActualWalkCochain31 (G) f).val)
        v (componentEquiv ((D₀).hom X (κ)) q b) h =
      componentEquiv ((D₀).hom X (κ)) n
        (-twist ((homLiftWalkDown31 (G) v).deg+r)
          ((D₀).m (show (homLiftWalkDown31 (G) v).deg+r+q=n by
              rw [homLiftWalkDown_deg31]; omega)
            (rawCoeff31 f.val (homLiftWalkDown31 (G) v) rfl) b)) := by
  rw [homLiftActualWalkCochain_coeff31,homLiftTermsUp_final31]
  have h₀ : (homLiftWalkDown31 (G) v).deg+(q-1+0)+r+1=n := by
    simpa only [homLiftWalkDown_deg31] using h
  change componentEquiv ((D₀).hom X (κ)) n
    (finalFace (rawCoeff31 f.val) (homLiftWalkDown31 (G) v) b h₀) = _
  unfold finalFace
  rw [originalResidueGraph_targetAction31 S]

#print axioms originalResidueLeftMixedCollapse_up31
#print axioms originalResidueLeftMixedFinal_up31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
