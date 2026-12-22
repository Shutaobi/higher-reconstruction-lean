import HigherReconstruction.DiagonalBRTVActualOrdinaryStableCMThetaRead31

/-! The ordinary functor of the actual stable-CM stalk comparison.
Both categorical laws are evaluated on the existing quotient representatives.
This furnishes neither a graded/triangulated functor nor its full faithfulness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable (k : Type) [Field k] {R I : Type} [CommRing R] [IsLocalRing R] [Algebra k R]
    [Fintype I] {F : P k I} (s : Fibre k R F)
local notation "SYref" => (actualSYReferenceSingularity31 k (R:=R))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualOrdinaryStableCMThetaFunctor31 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    CMObj R d ⥤ Table.OriginalHZeroObj31 (SYref).model.dg := by
  letI := actualOrdinaryStableCMCategory31 R d
  refine {
    obj := fun A => ⟨(SYref).coh.atModule A.val⟩
    map := fun {A B} x => actualOrdinaryStableCMThetaRead31 k A B x
    map_id := ?_
    map_comp := ?_ }
  · intro A
    change actualOrdinaryStableCMThetaRead31 k A A
      ((nulls R A.val.M A.val.M).mkQ LinearMap.id) =
        (SYref).model.dg.ident ((SYref).coh.atModule A.val)
    exact (actualOrdinaryStableCMThetaRead_mkQ31 k s aAff hcard hBase
      (A:=A) (B:=A) LinearMap.id).trans ((SYref).coh.one A.val)
  · intro A B C x y
    change actualOrdinaryStableCMThetaRead31 k A C (stableCompAfter31 x y) =
      (SYref).model.dg.comp (zero_add (0:ℤ))
        (actualOrdinaryStableCMThetaRead31 k B C y)
        (actualOrdinaryStableCMThetaRead31 k A B x)
    obtain ⟨f,hf⟩ := (nulls R A.val.M B.val.M).mkQ_surjective x
    obtain ⟨g,hg⟩ := (nulls R B.val.M C.val.M).mkQ_surjective y
    rw [← hf, ← hg, stableCompAfter_mkQ31]
    rw [actualOrdinaryStableCMThetaRead_mkQ31 k s aAff hcard hBase (A:=A) (B:=C) (g.comp f),
      actualOrdinaryStableCMThetaRead_mkQ31 k s aAff hcard hBase (A:=B) (B:=C) g,
      actualOrdinaryStableCMThetaRead_mkQ31 k s aAff hcard hBase (A:=A) (B:=B) f]
    exact (SYref).coh.mul (M:=A.val) (N:=B.val) (T:=C.val) f g

theorem actualOrdinaryStableCMThetaFunctor_map_class31 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) {A B : CMObj R d}
    (f : A.val.M →ₗ[R] B.val.M) :
    letI := actualOrdinaryStableCMCategory31 R d
    (actualOrdinaryStableCMThetaFunctor31 k s aAff hcard hBase).map
      (actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) f) =
        (SYref).coh.fromMap (M:=A.val) (N:=B.val) f :=
  actualOrdinaryStableCMThetaRead_mkQ31 k s aAff hcard hBase (A:=A) (B:=B) f

#print axioms actualOrdinaryStableCMThetaFunctor31
#print axioms actualOrdinaryStableCMThetaFunctor_map_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
