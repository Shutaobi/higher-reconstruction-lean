import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftHomLift31

/-! The left κ letter acts on the original graph's mixed row
X → κ by postcomposition. Its lifted derivative retains the two
terms of the original signed Koszul/Leibniz action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31 DiagonalWeights
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X : S.supported.Obj} {p q n : ℤ}

private abbrev originalResidueSignedSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueSignedSupport31 S
local notation "κ" => originalResidueInSupport31 S
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphLeftLetterUp_d31 (a : ((D₀).hom (κ) (κ)).X p) :
    ((liftTable (G)).hom (.inl ()) (.inl ())).d p
      ((originalResidueGraphLeftHomLift31 S).push () () p
        (componentEquiv ((D₀).hom (κ) (κ)) p a)) =
      (originalResidueGraphLeftHomLift31 S).push () () (p+1)
        (componentEquiv ((D₀).hom (κ) (κ)) (p+1) (((D₀).hom (κ) (κ)).d p a)) := rfl

theorem originalResidueGraphLeftMixedLetterUp31 (e : p+q=n)
    (a : ((D₀).hom (κ) (κ)).X p) (b : ((D₀).hom X (κ)).X q) :
    (liftTable (G)).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) e
      ((originalResidueGraphLeftHomLift31 S).push () () p (componentEquiv ((D₀).hom (κ) (κ)) p a))
      (componentEquiv ((D₀).hom X (κ)) q b) =
        componentEquiv ((D₀).hom X (κ)) n ((D₀).m e a b) := by
  rw [originalResidueGraphLeftHomLift_push_up31]
  change (liftTable (G)).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) e
      (componentEquiv ((G).hom (.inl ()) (.inl ())) p a)
      (componentEquiv ((G).hom (.inr X) (.inl ())) q b) = _
  exact (liftTable_m_up (G) (a:=.inr X) (b:=.inl ()) (c:=.inl ()) e a b).trans
    (congrArg (fun c : ((D₀).hom X (κ)).X n => componentEquiv ((D₀).hom X (κ)) n c)
      (originalResidueGraph_targetAction31 S (X:=X) e a b))

theorem originalResidueGraphLeftMixedLetterUp_d31 (e : p+q=n)
    (a : ((D₀).hom (κ) (κ)).X p) (b : ((D₀).hom X (κ)).X q) :
    ((liftTable (G)).hom (.inr X) (.inl ())).d n
      ((liftTable (G)).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) e
        ((originalResidueGraphLeftHomLift31 S).push () () p (componentEquiv ((D₀).hom (κ) (κ)) p a))
        (componentEquiv ((D₀).hom X (κ)) q b)) =
      componentEquiv ((D₀).hom X (κ)) (n+1)
        ((D₀).m (show p+1+q=n+1 by omega) (((D₀).hom (κ) (κ)).d p a) b +
          twist p ((D₀).m (show p+(q+1)=n+1 by omega) a (((D₀).hom X (κ)).d q b))) := by
  rw [originalResidueGraphLeftMixedLetterUp31 S e a b]
  exact (compEquiv_d ((D₀).hom X (κ)) n ((D₀).m e a b)).trans
    (congrArg (fun c : ((D₀).hom X (κ)).X (n+1) => componentEquiv ((D₀).hom X (κ)) (n+1) c)
      ((D₀).leibniz e a b))

#print axioms originalResidueGraphLeftLetterUp_d31
#print axioms originalResidueGraphLeftMixedLetterUp31
#print axioms originalResidueGraphLeftMixedLetterUp_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
