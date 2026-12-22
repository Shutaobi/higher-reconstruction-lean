import HigherReconstruction.HHLinearResolved

/-! Minimal application boundary for localization of the literal DG Hom.
No construction of K(Q), its localization, or its module object embedding
is silently assumed. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LocalizationBoundary
open HHArityCone BarCoderivation BarDesuspension

universe u
variable {k A R Q S T : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}
  (Y : Resolution P U) (W : RightAct k R T)

local notation "Z" => (fun p => LinearMap.ker (resolvedD Y W (p+1)))
local notation "B" => (fun p => LinearMap.range (LinearSystem.boundary (linearResolved Y W) p))

private theorem sign_squared (p : ℤ) :
    koszulSign k p * koszulSign k p = 1 := by
  unfold koszulSign
  split <;> simp

theorem actual_cycle_iff (p : ℤ) (f : resolvedCochains Y W (p+1)) :
    f ∈ LinearMap.ker (resolvedD Y W (p+1)) ↔ ∀ x : Y.X, f.val (Y.dg.δ x) = 0 := by
  constructor
  · intro h x
    have hp : resolvedD Y W (p+1) f = 0 := LinearMap.mem_ker.mp h
    have hx := congrArg (fun g : resolvedCochains Y W (p+1+1) => g.val x) hp
    change (resolvedD Y W (p+1) f).val x = 0 at hx
    rw [resolvedD_value] at hx
    have e := congrArg (fun z : T => koszulSign k (p+1+1) • z) hx
    simpa only [smul_smul,sign_squared,one_smul,smul_zero] using e
  · intro h
    apply LinearMap.mem_ker.mpr
    change resolvedD Y W (p+1) f = 0
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [resolvedD_value,h,smul_zero]
    rfl

theorem actual_boundary_iff (p : ℤ) (f : Z p) :
    f ∈ B p ↔ ∃ g : resolvedCochains Y W p,
      ∀ x : Y.X, f.val.val x = g.val (Y.dg.δ x) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨koszulSign k (p+1) • g,fun x => ?_⟩
    have e := congrArg (fun h : Z p => h.val.val x) hg
    exact e.symm
  · rintro ⟨g,hg⟩
    refine ⟨koszulSign k (p+1) • g, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (resolvedD Y W p (koszulSign k (p+1) • g)).val x = f.val.val x
    change koszulSign k (p+1) • (koszulSign k (p+1) • g.val (Y.dg.δ x)) = f.val.val x
    rw [smul_smul,sign_squared,one_smul,hg]

#print axioms actual_cycle_iff
#print axioms actual_boundary_iff

end HigherReconstruction.HHBarMap.LocalizationBoundary
end
