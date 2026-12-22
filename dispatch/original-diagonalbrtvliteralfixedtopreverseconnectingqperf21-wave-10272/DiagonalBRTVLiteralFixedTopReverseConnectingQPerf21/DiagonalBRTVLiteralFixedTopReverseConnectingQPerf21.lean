import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowPositiveQPerfNatural21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingNaturality21

/-! Reverse comparison of the *same supplied* projective-middle row
with the literal signed Coker suspension. The exact v₀ with
v₀j'=j_Q induces β on their fixed quotients, and its image is the
inverse change of positive suspension normalization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F) (aAff : Affine F)
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
local notation "A" => s.entryCok Q.down
local notation "J" => s.literalShiftFreeCoh31 Q.down
local notation "S" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "Lq" => (qAc R ⋙ qPerf31 R)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedTopReverseSignedQuotient_positiveQPerf21 [Module.Projective R J'.M]
    (v₀ : J'.M →ₗ[R] (J).M)
    (hᵢ : ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x)
    (β : S'.M →ₗ[R] (S).M)
    (hₚ : ∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) :
    letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
    let f : object S' ⟶ object S := SYStalk.StalkComplex.morphism (M:=S') (N:=S) β
    (Lq).map f ≫ (literalSignedShiftRowPositiveSuspensionIso21 s Q aAff).hom =
      (literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S' top).hom := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  let row : Slice R (A).M (J).M (S).M := literalSignedShiftSlice21 s Q aAff
  let f : object S' ⟶ object S := SYStalk.StalkComplex.morphism (M:=S') (N:=S) β
  let X := nativeShift31 (object A) 1
  let δ : (qAc R).obj (object S) ⟶ (qAc R).obj X :=
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=Q) J S row).1
  let δ' : (qAc R).obj (object S') ⟶ (qAc R).obj X :=
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=Q) J' S' top).1
  let ν : X ⟶ X := (literalStalkShiftOneNegIso21 A).hom
  have hAc : (qAc R).map f ≫ δ = δ' :=
    literalFixedStableRowsTopConnecting_naturalQAc21 s (Q:=Q) J' J S' S top row v₀ hᵢ β hₚ
  have hp : (Lq).map f ≫ (qPerf31 R).map δ = (qPerf31 R).map δ' := by
    calc
      _ = (qPerf31 R).map ((qAc R).map f ≫ δ) :=
        (Functor.map_comp (qPerf31 R) ((qAc R).map f) δ).symm
      _ = _ := congrArg (fun z : (qAc R).obj (object S') ⟶ (qAc R).obj X => (qPerf31 R).map z) hAc
  change (Lq).map f ≫ ((qPerf31 R).map δ ≫ (Lq).map ν) =
    (qPerf31 R).map δ' ≫ (Lq).map ν
  rw [← Category.assoc,hp]

theorem literalFixedTopReverseLift_recoversPositiveSuspension21 [Module.Projective R J'.M]
    (v₀ : J'.M →ₗ[R] (J).M)
    (hᵢ : ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x) :
    letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
    ∃ β : S'.M →ₗ[R] (S).M,
      (∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) ∧
      (Lq).map (show object S' ⟶ object S from SYStalk.StalkComplex.morphism (M:=S') (N:=S) β) =
        (literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S' top).hom ≫
          (literalSignedShiftRowPositiveSuspensionIso21 s Q aAff).inv := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  let r : Slice R (A).M (J).M (S).M := literalSignedShiftSlice21 s Q aAff
  let w : J'.M →ₗ[R] (S).M := r.p.comp v₀
  have hz (x : (A).M) : w (top.i x) = 0 := by
    have h : v₀ (top.i x) = r.i x := hᵢ x
    exact (congrArg (fun z : (J).M => r.p z) h).trans (r.zero x)
  obtain ⟨β,hβ⟩ := top.descend w hz
  have hβ' (z : J'.M) : β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z) := hβ z
  refine ⟨β,hβ',?_⟩
  let f : object S' ⟶ object S := SYStalk.StalkComplex.morphism (M:=S') (N:=S) β
  let e := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
  let e' := literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S' top
  have h : (Lq).map f ≫ e.hom = e'.hom :=
    literalFixedTopReverseSignedQuotient_positiveQPerf21 s Q aAff J' S' top v₀ hᵢ β hβ'
  change (Lq).map f = e'.hom ≫ e.inv
  apply (cancel_mono e.hom).mp
  exact h.trans (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

#print axioms literalFixedTopReverseSignedQuotient_positiveQPerf21
#print axioms literalFixedTopReverseLift_recoversPositiveSuspension21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
