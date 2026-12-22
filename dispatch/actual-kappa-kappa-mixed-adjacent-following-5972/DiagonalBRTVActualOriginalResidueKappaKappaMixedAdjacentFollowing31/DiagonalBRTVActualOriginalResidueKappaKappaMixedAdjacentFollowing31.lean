import HigherReconstruction.DiagonalBRTVActualOriginalResidueKappaKappaMixedCollapseCancel31
import HigherReconstruction.DiagonalWalkRecursion

/-! Native following faces for one specified κ,κ,mixed fork on
the original graph. Both shortened tails are nonempty. This
does not identify the middle κ,mixed,right fork or enumerate
scan positions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphKappaKappaMixedAdjacentFollowingFork_cancel31
    (f : TermsAt (G) r) (v : Table.Walk (G) (.inl ()) (.inl ()))
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inl ()) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inl ())).X t)
    (h : v.deg+(p-1+(q-1+(t-1+w.deg)))+r+2=n) :
    twist (v.deg+(r+1)+(p-1))
        (following f (n:=n) (p:=p+q) v
          ((G).m (a:=.inl ()) (b:=.inl ()) (c:=.inl ()) rfl a b)
          (.cons c w) (by simp only [deg_cons]; omega)) +
      twist ((v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))).deg+(r+1)+(q-1))
        (following f (n:=n) (p:=p) v a
          (.cons ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl b c) w)
          (by simp only [deg_cons]; omega)) = 0 := by
  simp only [following_cons]
  exact originalResidueGraphKappaKappaMixedDoubleCollapse_cancel31 S f v w a b c h

#print axioms originalResidueGraphKappaKappaMixedAdjacentFollowingFork_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
