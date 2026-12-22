import HigherReconstruction.PeifferOrdProjective

/-! # Concentrated projective resolution, with an explicit lower bound -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular BarDesuspension BarCoderivation
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

variable (h : Shape P)

abbrev single (P : DGSide M Λ) (X : Type u) [AddCommGroup X] [Module k X]
    [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X] :=
  concentrated P (rightAct k Λ X)

theorem at_zero (x : X) : x ∈ (single P X).weight 0 := by
  simp [single,concentrated]

theorem off_zero {i : ℤ} (hi : i ≠ 0) {x : X} (hx : x ∈ (single P X).weight i) : x = 0 := by
  simpa [single,concentrated,hi] using hx

theorem action (x : X) (b : Λ) :
    (single P X).action.act b x = op (P.π b) • x := rfl

variable [Module.Projective Λᵐᵒᵖ X]

include h in
theorem single_projective : (single P X).KProjective := by
  intro Y _ _ W ac p f hf cycle
  have lin (x : X) (b : Λ) : f (op b • x) = W.action.act b (f x) := by
    simpa only [action,h.id b] using hf.1 x b
  have grade (x : X) : f x ∈ W.weight p := by
    simpa only [zero_add] using hf.2 0 x (at_zero x)
  have van (x : X) : W.δ (f x) = 0 := by
    rw [cycle x]
    change koszulSign k p • f 0 = 0
    rw [map_zero,smul_zero]
  obtain ⟨g,gm,gr,gd⟩ := lift h W ac p f lin grade van
  refine ⟨g, ⟨?_,?_⟩,?_⟩
  · intro x b
    rw [action,h.id,gm]
  · intro i x hx
    by_cases hi : i=0
    · rw [hi,zero_add];exact gr x
    · rw [off_zero hi hx,map_zero]; exact Submodule.zero_mem _
  · intro x
    change W.δ (g x) - koszulSign k (p-1) • g 0 = f x
    rw [map_zero,smul_zero,sub_zero,gd]

def base (X : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [Module.Projective Λᵐᵒᵖ X] :
    Resolution P (rightAct k Λ X) where
  X := X
  dg := single P X
  spans := top_unique (le_iSup_of_le 0 (fun x _ => at_zero x))
  projective := single_projective h
  ε := LinearMap.id
  homogeneous := ⟨fun _ _ => rfl,fun i x hx => by rw [add_zero];exact hx⟩
  chain _ := rfl
  lift x := ⟨x,at_zero x,rfl,rfl⟩
  reflect _ _ _ _ e := ⟨0,Submodule.zero_mem _,e.symm⟩

def Bounded (D : Resolution P (rightAct k Λ X)) (n : ℕ) : Prop :=
  ∀ i : ℤ, i < -(n:ℤ) → ∀ x ∈ D.dg.weight i, x = 0

theorem base_bounded : Bounded (base h X) 0 :=
  fun i hi _ hx => off_zero (P:=P) (X:=X) (i:=i) (by omega) hx

#print axioms single_projective
#print axioms base
#print axioms base_bounded
end HigherReconstruction.PeifferBar.NCCR.Ord

