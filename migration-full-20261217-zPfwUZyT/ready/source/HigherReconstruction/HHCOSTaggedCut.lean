import HigherReconstruction.HHCOSWindowFollow

/-! # Arbitrary nonpositive represented cutoff, with the actual H⁰ label -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap
universe u
variable {k R S Q Q' J J' : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' S}
  {P : DGSide U Q} {P' : DGSide U' Q'} {X Y : AlgebraDG k}

namespace Tagged
variable {label : H X 0 → R} {label' : H Y 0 → S}
  (p : Tagged (X:=X) P label) (p' : Tagged (X:=Y) P' label')
  (φ : R ≃ₐ[k] S) {c : ℤ} (hc : c ≤ 0)
  (f : Zigzag (X.window c) (Y.window c))
set_option maxHeartbeats 2200000
set_option maxRecDepth 5300

/-- No independent read on any window: use the full augmentation label
on the inverse image under the actual cohomology of the projection. -/
def windowLabel {X : AlgebraDG k} {B : Type u} (label : H X 0 → B) {c : ℤ} (hc : c ≤ 0)
    (z : H (X.window c) 0) : B :=
  label ((X.windowEquiv hc le_rfl).symm z)

omit [Ring R] [Algebra k R] in
theorem windowLabel_project (z : H X 0) :
    windowLabel label hc (X.windowEquiv hc le_rfl z) = label z := by
  simp only [windowLabel, LinearEquiv.symm_apply_apply]

def toCutAt : Zigzag (truncated P c) (truncated P' c) :=
  move (endpoint P c) (endpoint P' c)
    (pull (p.edge.window c) (p'.edge.window c) f)

def zeroAtCut (P : DGSide U Q) (hc : c ≤ 0) (z : H ((side P).window c) 0) : R :=
  windowLabel (fun x : H (side P) 0 => project P x) hc z

theorem zero_endpoint (P : DGSide U Q) (z : H ((side P).window c) 0) :
    projectTrunc P hc ((endpoint P c).equiv 0 z) = zeroAtCut P hc z := by
  obtain ⟨x,rfl⟩ := ((side P).windowEquiv hc le_rfl).surjective z
  rw [endpoint_natural,projectTrunc_cut,zeroAtCut,windowLabel_project]

theorem windowLabel_square (z : H ((side P).window c) 0) :
    windowLabel label hc ((p.edge.window c).equiv 0 z) =
      zeroAtCut P hc z := by
  obtain ⟨x,rfl⟩ := ((side P).windowEquiv hc le_rfl).surjective z
  rw [Edge.window_natural,windowLabel_project,zeroAtCut,windowLabel_project,p.atZero]

theorem toCutAt_reads (hf : ∀ z,
    windowLabel label' hc (f.equiv 0 z) = φ (windowLabel label hc z)) :
    Reads φ hc (p.toCutAt p' f) :=
  move_zero (endpoint P c) (endpoint P' c)
    (r:=zeroAtCut P hc) (s:=zeroAtCut P' hc)
    (r':=projectTrunc P hc) (s':=projectTrunc P' hc)
    φ AlgEquiv.refl AlgEquiv.refl (fun z => zero_endpoint hc P z) (fun z => zero_endpoint hc P' z) _
    (pull_zero (p.edge.window c) (p'.edge.window c)
      (r:=zeroAtCut P hc) (s:=zeroAtCut P' hc)
      (r':=windowLabel label hc) (s':=windowLabel label' hc)
      φ AlgEquiv.refl AlgEquiv.refl (fun z => p.windowLabel_square hc z) (fun z => p'.windowLabel_square hc z) f hf)

theorem toCutAt_maps (q : Zigzag (side P) (side P'))
    (agree : ∀ i, (q.cut c).equiv i = (p.toCutAt p' f).equiv i)
    (i : ℤ) (l : c ≤ i) (u : i ≤ 0) (x : H X i) :
    f.equiv i (X.windowEquiv l u x) =
      Y.windowEquiv l u ((move p.edge p'.edge q).equiv i x) := by
  obtain ⟨z,rfl⟩ := (p.edge.equiv i).surjective x
  have e := congrArg (fun E => E ((P.cutArrow c).onH i z)) (agree i)
  change (q.cut c).equiv i ((P.cutArrow c).onH i z) =
    (p.toCutAt p' f).equiv i ((P.cutArrow c).onH i z) at e
  rw [q.cut_H l u,← endpoint_natural P l u,← endpoint_natural P' l u,toCutAt,move_eval] at e
  have l' := ((endpoint P' c).equiv i).injective e
  rw [move_eval,← p.edge.window_natural l u,← p'.edge.window_natural l u,l',pull_eval]

#print axioms windowLabel_square
#print axioms toCutAt_reads
#print axioms toCutAt_maps
end Tagged
end HigherReconstruction.HHPrimitive.COS

