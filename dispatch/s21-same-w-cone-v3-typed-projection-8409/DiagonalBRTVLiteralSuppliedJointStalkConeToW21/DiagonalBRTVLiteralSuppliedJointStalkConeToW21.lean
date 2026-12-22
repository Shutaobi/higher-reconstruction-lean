import HigherReconstruction.DiagonalBRTVLiteralNativeAndSuppliedCokerRows21
import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The cone of the actual signed joint relation (-g,j') compares
by a quasi-isomorphism to the very supplied W stalk. This is a qAc
statement on the enlarged middle B × J', not a distinguishedness
claim for the cone of g or a claim that qAc kills J'. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory CategoryTheory.Limits
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R : Type u} [CommRing R]

def literalSuppliedJointCoh21 (B J : Coh R) : Coh R where
  M := B.M × J.M
  group := inferInstance
  mod := inferInstance
  finite := by
    obtain ⟨SB, hBf, hBs⟩ := Submodule.fg_def.mp B.finite.1
    obtain ⟨SJ, hJf, hJs⟩ := Submodule.fg_def.mp J.finite.1
    refine ⟨Submodule.fg_def.mpr
      ⟨LinearMap.inl R B.M J.M '' SB ∪ LinearMap.inr R B.M J.M '' SJ,
        (hBf.image (LinearMap.inl R B.M J.M)).union (hJf.image (LinearMap.inr R B.M J.M)), ?_⟩⟩
    rw [LinearMap.span_inl_union_inr, hBs, hJs, Submodule.prod_top]

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R (s.entryCok T.down).M ⟶ W} {bW : ModuleCat.of R J'.M ⟶ W}
variable (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSuppliedJointStalkSlice21 :
    Slice R (s.entryCok Q.down).M (literalSuppliedJointCoh21 (s.entryCok T.down) J').M
      (literalSuppliedThirdCokerCoh21 s J' S' top g hW).M := by
  let bot := literalSuppliedCokerBottomSlice21 s J' S' top g hW
  have hleg := literalSuppliedCokerBottomSlice_reads21 s J' S' top g hW
  refine { i := Slice.topPushoutRelation21 top g
           p := Slice.exactRowsJointMap21 bot.i bW.hom
           inj := ?_
           onto := Slice.exactRowsJointMap_surjective21 top bot bW.hom hleg.2.2.2
           exactness := ?_ }
  · intro x y h
    exact top.inj (congrArg (fun b : (s.entryCok T.down).M × J'.M => b.2) h)
  · intro z
    have h := Slice.exactRowsJointMap_eqZero21 top bot g bW.hom hleg.2.2.1 hleg.2.2.2 z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := h.mp hz
      exact ⟨x,hx.symm⟩
    · rintro ⟨x,hx⟩
      exact h.mpr ⟨x,hx.symm⟩

theorem literalSuppliedJointStalkProjection_read21
    (y : (s.entryCok T.down).M) (z : J'.M) :
    (literalSuppliedJointStalkSlice21 s J' S' top g hW).p (y,z) = iW.hom y + bW.hom z ∧
    (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
      ((literalSuppliedJointStalkSlice21 s J' S' top g hW).p (y,z)) = top.p z := by
  constructor
  · rfl
  · let pW : (W : Type u) →ₗ[R] S'.M := (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
    have hleg := Slice.exactTop_suppliedPushoutDesc_legs21 top g hW
    have hi : pW (iW.hom y) = 0 := hleg.1 y
    have hb : pW (bW.hom z) = top.p z := hleg.2 z
    change pW (iW.hom y + bW.hom z) = top.p z
    calc
      _ = pW (iW.hom y) + pW (bW.hom z) := map_add pW _ _
      _ = _ := by rw [hi,zero_add,hb]

def literalSuppliedJointConeToW21 :
    ordinaryStalkCone31 (M:=s.entryCok Q.down)
      (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J')
      (literalSuppliedJointStalkSlice21 s J' S' top g hW).i ⟶
      object (literalSuppliedThirdCokerCoh21 s J' S' top g hW) :=
  let e := literalSuppliedJointStalkSlice21 s J' S' top g hW
  ordinaryStalkConeProjection31
    (A:=s.entryCok Q.down) (B:=literalSuppliedJointCoh21 (s.entryCok T.down) J')
    (C:=literalSuppliedThirdCokerCoh21 s J' S' top g hW) e.i e.p e.zero

theorem literalSuppliedJointConeToW_quasi21 :
    (quasiIso R) (literalSuppliedJointConeToW21 s J' S' top g hW) := by
  let e := literalSuppliedJointStalkSlice21 s J' S' top g hW
  exact ordinaryStalkConeProjection_quasi31
    (A:=s.entryCok Q.down) (B:=literalSuppliedJointCoh21 (s.entryCok T.down) J')
    (C:=literalSuppliedThirdCokerCoh21 s J' S' top g hW) e.i e.p e.zero
    e.inj e.onto (fun b hb => (e.exactness b).mp hb)

#print axioms literalSuppliedJointCoh21
#print axioms literalSuppliedJointStalkSlice21
#print axioms literalSuppliedJointStalkProjection_read21
#print axioms literalSuppliedJointConeToW21
#print axioms literalSuppliedJointConeToW_quasi21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
