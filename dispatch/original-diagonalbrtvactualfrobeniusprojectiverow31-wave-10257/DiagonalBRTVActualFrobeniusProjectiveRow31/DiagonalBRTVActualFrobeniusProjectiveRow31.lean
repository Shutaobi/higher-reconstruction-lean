import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalSelectedTwAllCM
import HigherReconstruction.FDFree
import HigherReconstruction.GMSummand

/-! A genuine projective-middle suspension row in the original exact
category of finite MCM (or zero) modules. Use the actual Coker
presentation and transport only the given source, retaining the
literal free middle and signed quotient. All three objects belong
to the same depth category, and scalar dual extension is proved. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable {k I R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [Fintype I] {F : P k I} (s : Fibre k R F)

structure ActualFrobeniusProjectiveRow31 {d : ℕ} (A : CMObj R d) where
  J : CMObj R d
  S : CMObj R d
  row : Slice R A.val.M J.val.M S.val.M
  free : Module.Free R J.val.M
  scalarExtends : row.Extends R

private def actualFrobeniusRowChangeSource31 {U V J S : Type}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup J] [Module R J] [AddCommGroup S] [Module R S]
    (row : Slice R U J S) (e : U ≃ₗ[R] V) : Slice R V J S where
  i := row.i.comp e.symm.toLinearMap
  p := row.p
  inj := row.inj.comp e.symm.injective
  onto := row.onto
  exactness j := by
    constructor
    · intro hj
      obtain ⟨u,hu⟩ := (row.exactness j).mp hj
      refine ⟨e u,?_⟩
      change row.i (e.symm (e u)) = j
      exact (congrArg (fun t : U => row.i t) (e.symm_apply_apply u)).trans hu
    · rintro ⟨v,hv⟩
      exact (row.exactness j).mpr ⟨e.symm v,hv⟩

omit [Fintype I] in
theorem actualLiteralFrobeniusFreeMiddleAtDepth31
    (Q : Z2.Label F) (d : ℕ) (hBase : Depth.AtLeast R R d) :
    let J := s.literalShiftFreeCoh31 Q.down
    Subsingleton J.M ∨ Depth.AtLeast R J.M d := by
  let J := s.literalShiftFreeCoh31 Q.down
  letI : Module.Free R J.M := literalShiftFreeCoh_freeFromOddRetract21 s Q.down
  letI : Module.Finite R J.M := J.finite
  change Subsingleton J.M ∨ Depth.AtLeast R J.M d
  by_cases h : Subsingleton J.M
  · exact Or.inl h
  · letI : Nontrivial J.M := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨l,hl,hm,hreg⟩ := hBase
    have hw : Depth.Weak J.M l := Depth.free l hreg.1
    exact Or.inr ⟨l,hl,hm,Depth.Trace.regular_of_weak hm hw⟩

def actualFrobeniusProjectiveRowOfCoker31 (aAff : Affine F) (d : ℕ)
    (hBase : Depth.AtLeast R R d) (A : CMObj R d) (Q : Z2.Label F)
    (e : (s.entryCok Q.down).M ≃ₗ[R] A.val.M) : ActualFrobeniusProjectiveRow31 A := by
  let J : CMObj R d := ⟨s.literalShiftFreeCoh31 Q.down,
    actualLiteralFrobeniusFreeMiddleAtDepth31 s Q d hBase⟩
  let S : CMObj R d := ⟨s.entryCok (Factor.literalSuspendFactor31 Q.down),
    s.literalEntryCokDepth31 aAff (Factor.literalSuspendFactor31 Q.down) d hBase⟩
  let row : Slice R (s.entryCok Q.down).M J.val.M S.val.M := literalSignedShiftSlice21 s Q aAff
  let rb : Slice R A.val.M J.val.M S.val.M := actualFrobeniusRowChangeSource31 row e
  refine ⟨J,S,rb,literalShiftFreeCoh_freeFromOddRetract21 s Q.down,?_⟩
  intro v
  obtain ⟨l,hl⟩ := literalSignedShift_extendsScalar21 s Q aAff.nonzerodivisor (v.comp e.toLinearMap)
  refine ⟨l,fun x => ?_⟩
  change l (literalShiftInclR31 s Q.down (e.symm x)) = v x
  have hx : l (literalShiftInclR31 s Q.down (e.symm x)) = v (e (e.symm x)) :=
    LinearMap.congr_fun hl (e.symm x)
  exact hx.trans (congrArg (fun t : A.val.M => v t) (e.apply_symm_apply x))

theorem actualFrobeniusProjectiveRow_originalArrows31 (aAff : Affine F) (d : ℕ)
    (hBase : Depth.AtLeast R R d) (Q : Z2.Label F) :
    let A : CMObj R d := ⟨s.entryCok Q.down, s.literalEntryCokDepth31 aAff Q.down d hBase⟩
    let E := actualFrobeniusProjectiveRowOfCoker31 s aAff d hBase A Q
      (LinearEquiv.refl R (s.entryCok Q.down).M)
    E.row.i = literalShiftInclR31 s Q.down ∧
      E.row.p = literalSignedShiftQuotientR21 s Q.down := by
  exact ⟨LinearMap.ext fun _ => rfl,rfl⟩

include s in
theorem actualFrobeniusProjectiveRow_nonempty31 (aAff : Affine F) (d : ℕ)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) (A : CMObj R d) :
    Nonempty (ActualFrobeniusProjectiveRow31 A) := by
  obtain ⟨T⟩ : Nonempty (_root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.AmbientPresentationOfCoh31 s A.val) := by
    have hA : Subsingleton A.val.M ∨ Depth.AtLeast R A.val.M d := A.property
    rcases hA with h₀ | h₁
    · exact ambientPresentationOfZero31 s A.val h₀
    · exact ambientPresentationOfDepth31 s aAff d hcard A.val h₁
  obtain ⟨Q,⟨e⟩⟩ := actualEntryCokOfAmbientPresentation31 s A.val T
  exact ⟨actualFrobeniusProjectiveRowOfCoker31 s aAff d hBase A Q e⟩

#print axioms actualLiteralFrobeniusFreeMiddleAtDepth31
#print axioms actualFrobeniusProjectiveRowOfCoker31
#print axioms actualFrobeniusProjectiveRow_originalArrows31
#print axioms actualFrobeniusProjectiveRow_nonempty31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
