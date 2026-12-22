import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingQAc21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21

/-! Move the literal negation through the connecting roof of the
original signed suspension row. Both commuting squares are before
localization, using the negative identity on its actual cone.
There is no additivity assumption on qAc. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (T : Z2.Label F)
local notation "A₀" => (s.entryCok T.down)
local notation "J₀" => (s.literalShiftFreeCoh31 T.down)
local notation "S₀" => (s.entryCok (Factor.literalSuspendFactor31 T.down))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSignedShiftQuotientStalkNeg21 : object S₀ ⟶ object S₀ :=
  SYStalk.StalkComplex.morphism (M:=S₀) (N:=S₀)
    (-(LinearMap.id : (S₀).M →ₗ[R] (S₀).M))

private theorem literalSignedRoofNegChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n z, f.app n z = g.app n z) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

variable [Fintype I] (aAff : Affine F)

theorem literalSignedShiftConnecting_negNaturalityQAc21 :
    (qAc R).map (literalSignedShiftQuotientStalkNeg21 s T) ≫
      (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₀
        (literalSignedShiftSlice21 s T aAff)).1 =
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₀
        (literalSignedShiftSlice21 s T aAff)).1 ≫
      (qAc R).map (literalStalkShiftOneNegIso21 A₀).hom := by
  let top : Slice R (A₀).M (J₀).M (S₀).M := literalSignedShiftSlice21 s T aAff
  let E : BoundedCoh R := ordinaryStalkCone31 (M:=A₀) (N:=J₀) top.i
  let X : BoundedCoh R := nativeShift31 (object A₀) 1
  let Y : BoundedCoh R := object S₀
  let ε : E ⟶ Y := literalFixedStableRowsTopStalkProjection21 s (Q:=T) J₀ S₀ top
  let p : E ⟶ X := literalFixedStableRowsTopSourceProjection21 s (Q:=T) J₀ S₀ top
  let eNeg : E ⟶ E := (show Chain E.cochain E.cochain from {
    app i := -(LinearMap.id : E.cochain.X i →ₗ[R] E.cochain.X i)
    comm i z := by
      change E.cochain.d i (-z) = -(E.cochain.d i z)
      exact map_neg _ _ })
  let yNeg : Y ⟶ Y := literalSignedShiftQuotientStalkNeg21 s T
  let xNeg : X ⟶ X := (literalStalkShiftOneNegIso21 A₀).hom
  have hε : eNeg ≫ ε = ε ≫ yNeg := by
    let c : Chain E.cochain Y.cochain := ε
    change Chain.comp c eNeg = Chain.comp yNeg c
    apply literalSignedRoofNegChain_ext21
    intro n z
    by_cases hn : n = 0
    · subst n
      change c.app 0 (-z) = -(c.app 0 z)
      exact map_neg _ _
    · exact @Subsingleton.elim (Y.cochain.X n)
        (SYStalk.StalkComplex.nonzero_degree_trivial S₀ n hn) _ _
  have hp : eNeg ≫ p = p ≫ xNeg := by
    let c : Chain E.cochain X.cochain := p
    change Chain.comp c eNeg = Chain.comp xNeg c
    apply literalSignedRoofNegChain_ext21
    intro n z
    change c.app n (-z) = -(c.app n z)
    exact map_neg _ _
  let L := qAc R
  let conn : L.obj Y ⟶ L.obj X :=
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₀ top).1
  have hc : L.map ε ≫ conn = L.map p :=
    (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₀ top).2
  letI : IsIso (L.map ε) := qAc_inverts (R:=R) ε
    (literalFixedStableRowsTopStalkProjection_quasi21 s (Q:=T) J₀ S₀ top)
  change L.map yNeg ≫ conn = conn ≫ L.map xNeg
  apply (cancel_epi (L.map ε)).mp
  calc
    _ = (L.map ε ≫ L.map yNeg) ≫ conn := (Category.assoc _ _ _).symm
    _ = L.map (ε ≫ yNeg) ≫ conn := by rw [Functor.map_comp L ε yNeg]
    _ = L.map (eNeg ≫ ε) ≫ conn := by rw [hε]
    _ = L.map eNeg ≫ L.map ε ≫ conn := by rw [Functor.map_comp L eNeg ε,Category.assoc]
    _ = L.map eNeg ≫ L.map p := by rw [hc]
    _ = L.map (eNeg ≫ p) := (Functor.map_comp L eNeg p).symm
    _ = L.map (p ≫ xNeg) := congrArg (fun g : E ⟶ X => L.map g) hp
    _ = L.map p ≫ L.map xNeg := Functor.map_comp L p xNeg
    _ = (L.map ε ≫ conn) ≫ L.map xNeg := by rw [hc]
    _ = _ := Category.assoc _ _ _

#print axioms literalSignedShiftQuotientStalkNeg21
#print axioms literalSignedShiftConnecting_negNaturalityQAc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
