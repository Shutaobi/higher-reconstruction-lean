import HigherReconstruction.PaperJoins.Sec085CanonicalGammaInverseGradeMaskedParts

/- The two sides of the actual computation are joined at the level of an
abstract dg table with its given projection. Neither a theorem about any
unrelated quotient nor a compatibility assumption is used here: in the
specialization the expansion premise is supplied by the earlier rfl
theorem on the original physical map. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita HigherReconstruction.Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre DiagonalClasses
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (S : BRTV.Singularity k R) (N T : BRTV.Coh R) (f : N.M →ₗ[R] T.M)

/-- Explicit type of literal reading: no postulated square and no
quantification over a candidate SY action. -/
abbrev OriginalStalkIsLiteralAtProjection85
    (z : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule N) (S.coh.atModule T)) : Prop :=
  z = (actualNativeTestPeriodicGrade31 S.model.dg (S.coh.atModule N) (S.coh.atModule T) 0
    (S.coh.fromMap (M:=N) (N:=T) f)).val

/-- The premise is only the unfolding of the old inverse-stalk functor.
Its two Match maps, the old World, the fully faithful embedding, and the
ordinary map are fixed by S. -/
theorem actualOriginalStalkLiteralFromExpandedProjection85
    {z : (actualNativeTableOldWorld85 S.model.dg).G.Hom (S.coh.atModule N) (S.coh.atModule T)}
    (h : z = ((actualNativeTableOldWorld85 S.model.dg).B.zeroClass (S.coh.atModule N) (S.coh.atModule T)
      (actualTableHZeroPreimage85 (actualNativeTableOldWorldReadEmbedding85 S.model.dg)
        (S.coh.atModule N) (S.coh.atModule T)
        (onH (Table.post ((actualNativeTableOldWorldReadEmbedding85 S.model.dg).obj (S.coh.atModule N))
          (Table.Match.refl S.model.dg (S.coh.atModule T)).g) 0
          (onH (Table.pre (S.coh.atModule T)
            (Table.Match.refl S.model.dg (S.coh.atModule N)).f) 0
            (S.coh.fromMap (M:=N) (N:=T) f))))).val) :
    OriginalStalkIsLiteralAtProjection85 S N T f z :=
  h.trans (actualOldWorldReflInverseGraded85 S.model.dg (S.coh.atModule N) (S.coh.atModule T)
    (S.coh.fromMap (M:=N) (N:=T) f))

#print axioms actualOriginalStalkLiteralFromExpandedProjection85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end