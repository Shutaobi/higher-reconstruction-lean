import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowPositiveQPerfNatural21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingNaturality21

/-! The exact old top change of middle, with the same original source.
The suspension quotient arrow is the given one from that very square;
both connecting roofs use the identical positive sign on A[1]. -/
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

theorem literalFixedTopSignedQuotient_positiveQPerf21 [Module.Projective R J'.M]
    (u₀ : (J).M →ₗ[R] J'.M)
    (hᵢ : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (α : (S).M →ₗ[R] S'.M)
    (hₚ : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z)) :
    letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
    let f : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
    (Lq).map f ≫ (literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S' top).hom =
      (literalSignedShiftRowPositiveSuspensionIso21 s Q aAff).hom := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  let row : Slice R (A).M (J).M (S).M := literalSignedShiftSlice21 s Q aAff
  let f : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
  let X := nativeShift31 (object A) 1
  let δ : (qAc R).obj (object S) ⟶ (qAc R).obj X :=
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=Q) J S row).1
  let δ' : (qAc R).obj (object S') ⟶ (qAc R).obj X :=
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=Q) J' S' top).1
  let ν : X ⟶ X := (literalStalkShiftOneNegIso21 A).hom
  have hAc : (qAc R).map f ≫ δ' = δ :=
    literalFixedStableRowsTopConnecting_naturalQAc21 s (Q:=Q) J J' S S' row top u₀ hᵢ α hₚ
  have hp : (Lq).map f ≫ (qPerf31 R).map δ' = (qPerf31 R).map δ := by
    calc
      _ = (qPerf31 R).map ((qAc R).map f ≫ δ') :=
        (Functor.map_comp (qPerf31 R) ((qAc R).map f) δ').symm
      _ = _ := congrArg (fun z : (qAc R).obj (object S) ⟶ (qAc R).obj X => (qPerf31 R).map z) hAc
  change (Lq).map f ≫ ((qPerf31 R).map δ' ≫ (Lq).map ν) =
    (qPerf31 R).map δ ≫ (Lq).map ν
  rw [← Category.assoc, hp]

#print axioms literalFixedTopSignedQuotient_positiveQPerf21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
