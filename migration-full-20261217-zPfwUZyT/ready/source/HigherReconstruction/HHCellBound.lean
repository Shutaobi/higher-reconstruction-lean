import HigherReconstruction.HHCellDetection
import HigherReconstruction.HHLinearResolved

/-!
# From detection to an actual linear embedding of derived Hom

We choose a linear section of cycles → cohomology over k, then evaluate
on the finite detection set. This does not require evaluation itself to
vanish on coboundaries. It gives an injection and proves finite generation
without the common pitfall of reading finrank 0 as vanishing.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

variable {U : RightAct k R S} (D : Resolution P U) (W : RightAct k R T)

def eval (p : ℤ) (s : Finset D.X) :
    LinearMap.ker ((linearResolved D W).d (p+1)) →ₗ[k] (↥s → T) where
  toFun F x := F.val.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_kernel (p : ℤ) (s : Finset D.X) (hs : Detects D.dg W (p+1) s) :
    LinearMap.ker (eval D W p s) ≤ LinearMap.range ((linearResolved D W).boundary p) := by
  intro F hF
  have hf : LinearAt D.dg W (p+1) F.val.val := F.val.property
  have hd (x : D.X) : F.val.val (D.dg.δ x) = 0 := by
    have e : resolvedD D W (p+1) F.val = 0 := F.property
    have h := resolvedD_value D W (p+1) F.val x
    rw [e] at h
    have h' := congrArg (fun y : T => koszulSign k (p+1+1) • y) h
    dsimp only at h'
    rw [sign_smul_involutive] at h'
    exact h'.symm.trans (smul_zero _)
  have h0 (x : D.X) (hx : x ∈ s) : F.val.val x = 0 :=
    congrFun (LinearMap.mem_ker.mp hF) (⟨x,hx⟩ : ↥s)
  obtain ⟨g,hg,eg⟩ := hs F.val.val hf hd h0
  rw [show p+1-1 = p by omega] at hg
  let G : resolvedCochains D W p := ⟨g,hg⟩
  refine ⟨koszulSign k (p+1) • G,Subtype.ext (Subtype.ext (LinearMap.ext ?_))⟩
  intro x
  change koszulSign k (p+1) • (koszulSign k (p+1) • g (D.dg.δ x)) = F.val.val x
  rw [sign_smul_involutive,eg]

theorem embeds (p : ℤ) (s : Finset D.X) (hs : Detects D.dg W p s) :
    ∃ e : ResolvedH D W p →ₗ[k] (↥s → T), Function.Injective e := by
  let B := LinearMap.range ((linearResolved D W).boundary (p-1))
  obtain ⟨sectionH,h⟩ := B.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective B))
  refine ⟨(eval D W (p-1) s).comp sectionH, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hs' : Detects D.dg W (p-1+1) s := by rw [sub_add_cancel]; exact hs
  have hb : sectionH x ∈ B := eval_kernel D W (p-1) s hs' hx
  have e : B.mkQ (sectionH x) = x := LinearMap.congr_fun h x
  exact e.symm.trans ((Submodule.Quotient.mk_eq_zero B).mpr hb)

theorem finite_of_detected [FiniteDimensional k T] (p : ℤ)
    (hd : Detected D.dg W p) : Module.Finite k (ResolvedH D W p) := by
  obtain ⟨s,hs⟩ := hd
  obtain ⟨e,he⟩ := embeds D W p s hs
  exact Module.Finite.of_injective e he

end
end HigherReconstruction.HHCells
