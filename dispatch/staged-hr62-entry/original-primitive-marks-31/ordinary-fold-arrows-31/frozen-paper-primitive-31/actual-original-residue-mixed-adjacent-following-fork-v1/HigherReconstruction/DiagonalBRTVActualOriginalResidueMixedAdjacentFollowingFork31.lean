import HigherReconstruction.DiagonalBRTVActualOriginalResidueMixedDoubleCollapseCancel31
import HigherReconstruction.DiagonalWalkRecursion

/-! Native following-face readback at one given adjacent fork on
the literal κ graph. The original three cons letters are the κ
letter, the mixed letter, and the right letter. The two actual
shortened suffixes are nonempty; no finite enumeration is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphMixedAdjacentFollowingFork_cancel31
    (f : TermsAt (G) r) (v : Table.Walk (G) (.inl ()) (.inl ()))
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (h : v.deg+(p-1+(q-1+(t-1+w.deg)))+r+2=n) :
    twist (v.deg+(r+1)+(p-1))
        (following f (n:=n) (p:=p+q) v
          ((G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl a b)
          (.cons c w) (by simp only [deg_cons]; omega)) +
      twist ((v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))).deg+(r+1)+(q-1))
        (following f (n:=n) (p:=p) v a
          (.cons ((G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl b c) w)
          (by simp only [deg_cons]; omega)) = 0 := by
  simp only [following_cons]
  exact originalResidueGraphMixedDoubleCollapse_cancel31 S f v w a b c h

#print axioms originalResidueGraphMixedAdjacentFollowingFork_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
