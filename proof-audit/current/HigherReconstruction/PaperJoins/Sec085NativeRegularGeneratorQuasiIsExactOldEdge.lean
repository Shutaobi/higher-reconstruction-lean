import HigherReconstruction.PaperJoins.Sec085NativeSingletonRecoversOriginalRegularAction

/-! Quasi-fully-faithfulness of the selected ordinary Morita arrow on
the one representable gives a quasi-isomorphism of precisely its total
algebra map. Read both directions on original cycles and boundaries. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita CategoryTheory
open DiagonalTower (Quasi)
open TableHomLift31 (downChain_quasi31)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] {D : AlgebraDG k} {Y : Periodic.Cat.World.{0,1} k}
  (j : nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 Y)

theorem actualNativeRegularHomQuasiGivesExactOldAlgebraEdge85
    (hq : Quasi (j.strict.map PUnit.unit PUnit.unit)) :
    (actualMarkedActionRecoveredFromNativeRegularArrow85 j).act.QuasiIso := by
  let T := Y.B.endDG (j.obj PUnit.unit)
  let f : StrictDG D.W D.d T.W T.d := (actualMarkedActionRecoveredFromNativeRegularArrow85 j).act
  let g := actualNativeRegularArrowAtPointChain85 j
  have qg : Quasi g := downChain_quasi31 _ hq
  have hf : ∀ (i : ℤ) (x : D.W i), f.alg x.val = (g.app i x).val :=
    actualNativeRegularArrowHasExactlyTheseCoefficients85 j
  change ∀ n : ℤ, Function.Bijective (f.onH n)
  intro n
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1, by omega⟩
  constructor
  · have hz : ∀ t : H D (m+1), f.onH (m+1) t = 0 → t=0 := by
      intro t eq
      obtain ⟨x,rfl⟩ := (At.boundaries D.W D.d (m+1)).mkQ_surjective t
      rw [f.onH_mk,At.zero_iff,add_sub_cancel_right] at eq
      obtain ⟨b,hb,db⟩ := eq
      let xx : D.W (m+1) := ⟨x.val,x.property.1⟩
      have hx : (DGRight.indexed D).c.d (m+1) xx = 0 := Subtype.ext x.property.2
      have hb' : (Y.B.chain.table.hom (j.obj PUnit.unit) (j.obj PUnit.unit)).d m
          (⟨b,hb⟩ : T.W m) = g.app (m+1) xx :=
        Subtype.ext ((show T.d b = f.alg x.val from db).trans (hf (m+1) xx))
      obtain ⟨a,ha⟩ := qg.detect m xx hx ⟨⟨b,hb⟩,hb'⟩
      rw [At.zero_iff,add_sub_cancel_right]
      exact ⟨a.val,a.property,congrArg Subtype.val ha⟩
    intro x y h
    apply sub_eq_zero.mp
    exact hz (x-y) (by rw [map_sub,h,sub_self])
  · intro y
    obtain ⟨z,rfl⟩ := (At.boundaries T.W T.d (m+1)).mkQ_surjective y
    let zz : T.W (m+1) := ⟨z.val,z.property.1⟩
    have hz : (Y.B.chain.table.hom (j.obj PUnit.unit) (j.obj PUnit.unit)).d (m+1) zz = 0 :=
      Subtype.ext z.property.2
    obtain ⟨x,hx,w,hw⟩ := qg.lift m zz hz
    let xc : At.cycles D.W D.d (m+1) :=
      ⟨x.val,x.property,congrArg Subtype.val hx⟩
    refine ⟨(At.boundaries D.W D.d (m+1)).mkQ xc,?_⟩
    rw [f.onH_mk,← sub_eq_zero,← map_sub,At.zero_iff,add_sub_cancel_right]
    refine ⟨-w.val,(T.W m).neg_mem w.property,?_⟩
    let v₀ : T.T := (g.app (m+1) x).val
    let w₀ : T.T := w.val
    have h : v₀ + T.d w₀ = z.val := congrArg (fun a : T.W (m+1) => (a.val : T.T)) hw
    have hv : f.alg x.val = v₀ := hf (m+1) x
    change T.d (-w₀) = f.alg x.val - z.val
    rw [map_neg,hv,← h]
    abel

#print axioms actualNativeRegularHomQuasiGivesExactOldAlgebraEdge85
end HigherReconstruction.PeifferBar.Adjoined
end