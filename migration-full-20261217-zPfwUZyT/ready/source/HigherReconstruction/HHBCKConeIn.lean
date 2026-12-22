import HigherReconstruction.HHBCKConeObject

/-! The canonical inclusion into the cone of a map with an acyclic
source is a quasi-isomorphism. No long exact sequence is assumed. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK.Closed
open CategoryTheory DGSide
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y : Obj P} (f : Closed X Y)
    (ac : X.dg.Acyclic)
include ac

theorem coneIn_inj (i : ℤ) : Function.Injective (f.coneIn.onH i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨y,rfl⟩ := (At.boundaries Y.dg.weight Y.dg.δ i).mkQ_surjective z
  intro hy
  change (At.boundaries f.cone.weight f.cone.δ i).mkQ (f.coneIn.cycles i y) = 0 at hy
  obtain ⟨w,hw,e⟩ := (At.zero_iff _).mp hy
  change w ∈ f.cone.weight (i-1) at hw
  rw [cone_grade,sub_add_cancel] at hw
  change (Y.dg.δ w.1 + f.f w.2,-X.dg.δ w.2) = (y.val,(0:X.V)) at e
  obtain ⟨ey,ex⟩ := Prod.mk.inj e
  obtain ⟨u,hu,eu⟩ := ac i w.2 hw.2 (neg_eq_zero.mp ex)
  apply (At.zero_iff _).mpr
  refine ⟨w.1 + f.f u,Submodule.add_mem _ hw.1 ?_,?_⟩
  · simpa only [add_zero] using f.graded.2 (i-1) u hu
  · rw [map_add,f.chain,eu,ey]

theorem coneIn_surj (i : ℤ) : Function.Surjective (f.coneIn.onH i) := by
  intro h
  obtain ⟨z,rfl⟩ := (At.boundaries f.cone.weight f.cone.δ i).mkQ_surjective h
  obtain ⟨hy,hx⟩ := (f.cone_grade i z.val).mp z.property.1
  have e : (Y.dg.δ z.val.1 + f.f z.val.2,-X.dg.δ z.val.2) = ((0:Y.V),(0:X.V)) := z.property.2
  obtain ⟨ey,ex⟩ := Prod.mk.inj e
  obtain ⟨u,hu,eu⟩ := ac (i+1) z.val.2 hx (neg_eq_zero.mp ex)
  rw [add_sub_cancel_right] at hu
  have hfu : f.f u ∈ Y.dg.weight i := by simpa only [add_zero] using f.graded.2 i u hu
  have d : Y.dg.δ (z.val.1 + f.f u) = 0 := by rw [map_add,f.chain,eu,ey]
  let y : At.cycles Y.dg.weight Y.dg.δ i := ⟨z.val.1 + f.f u,Submodule.add_mem _ hy hfu,d⟩
  refine ⟨(At.boundaries Y.dg.weight Y.dg.δ i).mkQ y,?_⟩
  change (At.boundaries f.cone.weight f.cone.δ i).mkQ (f.coneIn.cycles i y) =
    (At.boundaries f.cone.weight f.cone.δ i).mkQ z
  rw [← sub_eq_zero,← map_sub,At.zero_iff]
  refine ⟨((0:Y.V),u),?_,?_⟩
  · rw [cone_grade,sub_add_cancel]
    exact ⟨Submodule.zero_mem _,hu⟩
  · change (Y.dg.δ 0 + f.f u,-X.dg.δ u) =
      (z.val.1 + f.f u - z.val.1,(0:X.V)-z.val.2)
    rw [map_zero,zero_add,eu,add_sub_cancel_left,zero_sub]

theorem coneIn_quasi : quasi P (asClass f.coneIn) :=
  fun i => ⟨f.coneIn_inj ac i,f.coneIn_surj ac i⟩

#print axioms coneIn_inj
#print axioms coneIn_surj
#print axioms coneIn_quasi
end HigherReconstruction.HHBarMap.LiteralK.Closed
end
