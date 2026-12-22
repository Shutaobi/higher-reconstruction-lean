import HigherReconstruction.HHBCKCone

/-! The cone is an actual object: its integer-graded pieces span the
product and are independent. This is stronger than being a test target
for projectivity. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK.Closed
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y : Obj P} (f : Closed X Y)

theorem cone_spans : (⨆ i, f.cone.weight i) = ⊤ := by
  let V := ⨆ i, f.cone.weight i
  have hy : (⨆ i, Y.dg.weight i) ≤ V.comap (LinearMap.inl k Y.V X.V) := by
    refine iSup_le fun i y h => ?_
    exact (le_iSup f.cone.weight i) (show (y,(0:X.V)) ∈ f.cone.weight i from
      ⟨h,Submodule.zero_mem _⟩)
  have hx : (⨆ i, X.dg.weight i) ≤ V.comap (LinearMap.inr k Y.V X.V) := by
    refine iSup_le fun i x h => ?_
    change ((0:Y.V),x) ∈ V
    apply le_iSup f.cone.weight (i-1)
    rw [cone_grade,sub_add_cancel]
    exact ⟨Submodule.zero_mem _,h⟩
  rw [X.spans] at hx
  rw [Y.spans] at hy
  apply top_unique
  rintro ⟨y,x⟩ _
  have h₁ : (y,(0:X.V)) ∈ V := hy Submodule.mem_top
  have h₂ : ((0:Y.V),x) ∈ V := hx Submodule.mem_top
  simpa using V.add_mem h₁ h₂

theorem cone_independent : iSupIndep f.cone.weight := by
  intro i
  let V := ⨆ j, ⨆ (_:j ≠ i), f.cone.weight j
  have hy : V ≤ (⨆ j, ⨆ (_:j ≠ i), Y.dg.weight j).comap (LinearMap.fst k Y.V X.V) := by
    refine iSup_le fun j => iSup_le fun h => ?_
    intro z hz
    change z.1 ∈ (⨆ n, ⨆ (_:n ≠ i), Y.dg.weight n)
    have sub : Y.dg.weight j ≤ (⨆ n, ⨆ (_:n ≠ i), Y.dg.weight n) :=
      le_iSup_of_le j (le_iSup_of_le h le_rfl)
    exact sub ((f.cone_grade j z).mp hz).1
  have hx : V ≤ (⨆ j, ⨆ (_:j ≠ i+1), X.dg.weight j).comap (LinearMap.snd k Y.V X.V) := by
    refine iSup_le fun j => iSup_le fun h => ?_
    intro z hz
    change z.2 ∈ (⨆ n, ⨆ (_:n ≠ i+1), X.dg.weight n)
    have sub : X.dg.weight (j+1) ≤ (⨆ n, ⨆ (_:n ≠ i+1), X.dg.weight n) :=
      le_iSup_of_le (j+1) (le_iSup_of_le (by omega : j+1 ≠ i+1) le_rfl)
    exact sub ((f.cone_grade j z).mp hz).2
  apply Submodule.disjoint_def.mpr
  intro z hi ho
  obtain ⟨zy,zx⟩ := (f.cone_grade i z).mp hi
  exact Prod.ext ((Submodule.disjoint_def.mp (Y.independent i)) z.1 zy (hy ho))
    ((Submodule.disjoint_def.mp (X.independent (i+1))) z.2 zx (hx ho))

def coneObj : Obj P where
  V := Y.V × X.V
  dg := f.cone
  spans := f.cone_spans
  independent := f.cone_independent

def coneIn : Closed Y f.coneObj where
  f := LinearMap.inl k Y.V X.V
  graded := by
    refine ⟨fun y q => ?_,fun i y hy => ?_⟩
    · change (Y.dg.action.act q y,(0:X.V)) = f.cone.action.act q (y,0)
      rw [cone_act]
      simp
    · rw [add_zero]
      exact ⟨hy,Submodule.zero_mem _⟩
  chain y := by
    change (Y.dg.δ y + f.f 0,-X.dg.δ 0) = (Y.dg.δ y,(0:X.V))
    rw [map_zero,map_zero,neg_zero,add_zero]

#print axioms cone_spans
#print axioms cone_independent
#print axioms coneObj
#print axioms coneIn
end HigherReconstruction.HHBarMap.LiteralK.Closed
end
