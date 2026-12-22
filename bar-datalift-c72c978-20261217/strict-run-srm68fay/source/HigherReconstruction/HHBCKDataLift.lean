import HigherReconstruction.HHBCKCosRealize
import HigherReconstruction.HHCOSWindowFollow

/-! §5.3, lines 2331–2345: lift the actual prescribed window path
to a two-sided minimal isomorphism F before using any COS envelope.
The projection equation retains this f (not just its degree-zero map). -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide HHArityCone COS Rebase
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect BarConcreteLifting
open PeifferLinear PeifferBridge TwoTerm
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 140000

variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

abbrev stageTransfer (x : COS.ThreeData (presentation W)) :
    NCCR.Transfer (presentation W) := ⟨x.A,x.M,x.t,x.qi,x.m,x.coords⟩

structure MarkedProjection (a : NCCR.Transfer (presentation W))
    (b : NCCR.Transfer (presentation Z)) (p : COS.Zigzag (window W) (window Z)) where
  f : Rebase.Arrow (Cut.model a.M a.m (suspendedCutoff 3 (by decide)))
    (Cut.model b.M b.m (suspendedCutoff 3 (by decide)))
  tracks : COS.Represents a.t b.t a.qi b.qi a.m b.m 3 (by decide)
    ((tagged W).toCut (tagged Z) p) f
  mark : Realizes φ (Cut.model a.M a.m (suspendedCutoff 3 (by decide)))
    (Cut.model b.M b.m (suspendedCutoff 3 (by decide))) f.f
  F : Rebase.Iso φ a.M b.M
  square : (expand (Cut.down k b.M.g (1-3))).comp (expand F.f) =
    (expand f.f).comp (expand (Cut.down k a.M.g (1-3)))

namespace MarkedProjection
variable {W Z φ}

theorem strict
    {a : NCCR.Transfer (presentation W)} {b : NCCR.Transfer (presentation Z)}
    {p : COS.Zigzag (window W) (window Z)} (v : MarkedProjection W Z φ a b p)
    (E : COS.Envelope a.M a.m) : Nonempty (Realization W Z φ a b E v.F) :=
  realizeOnQuotients W Z φ a b E v.F

end MarkedProjection

variable (a : COS.ThreeData (presentation W)) (b : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (T : Type u) [CommRing T] [Algebra k T] [Algebra T W.words.fragment.H0]
  [IsScalarTower k T W.words.fragment.H0] [IsNoetherianRing T] [Module.Finite T W.words.fragment.H0]
  [IsLocalRing T] [IsAdicComplete (IsLocalRing.maximalIdeal T) T]
  (residue : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))

include roots residue in
theorem window_to_minimal (p : COS.Zigzag (window W) (window Z))
    (hp : ∀ x, windowH0 Z (p.equiv 0 x) = φ (windowH0 W x)) :
    Nonempty (MarkedProjection W Z φ (stageTransfer W a) (stageTransfer Z b) p) := by
  let q := (tagged W).toCut (tagged Z) p
  have r : COS.Reads φ (dgCutoff 3 (by decide)) q :=
    (tagged W).toCut_reads (tagged Z) (read:=windowH0 W) (read':=windowH0 Z)
      φ (fullH0_natural W) (fullH0_natural Z) p hp
  obtain ⟨f,hf⟩ := COS.representative a.t b.t a.qi b.qi a.m b.m 3 (by decide) q
  have mark := (COS.representative_label φ a.t b.t a.qi b.qi a.m b.m 3 (by decide)
    a.coords b.coords q f hf).mp r
  have label := Rebase.stagePhi_unique φ a.m b.m (suspendedCutoff 3 (by decide))
    a.coords b.coords f hf.2.1 mark
  have ext : Rebase.Extension φ a.m b.m (suspendedCutoff 3 (by decide)) f := by
    rw [← label]
    exact (Rebase.postnikov a.t b.t a.qi b.qi a.m b.m 3 (by decide)
      a.coords b.coords a.fg b.fg a.above b.above roots T residue f hf.1 hf.2.1).1.mpr
      (Rebase.matches_delta _ (presentation W) (presentation Z) a.delta b.delta)
  obtain ⟨F,square⟩ := ext
  exact ⟨⟨f,hf,mark,F,square⟩⟩

#print axioms stageTransfer
#print axioms MarkedProjection.strict
#print axioms window_to_minimal
end HigherReconstruction.PeifferBar.Adjoined
end
