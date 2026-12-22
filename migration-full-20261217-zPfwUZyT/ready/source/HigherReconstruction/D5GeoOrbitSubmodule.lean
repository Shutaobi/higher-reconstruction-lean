import HigherReconstruction.D5GeoOrbitClass
import Mathlib.GroupTheory.GroupAction.Defs
/-! The carriers from the transport calculation are the literal cyclic
submodules over the centre of the reduced algebra. The acting group is
Autₖ(A) via its canonical semilinear transport, not GL of the ambient
cochains. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
variable {k : Type u} [Field k] {Λ Γ A : Type u} [Ring Λ] [Ring Γ] [Ring A]
  [Algebra k Λ] [Algebra k Γ] [Algebra k A]
  (W : HAdjoin.Data k Λ)
  (Z : HAdjoin.Data k Γ)
  (F : Pack k W.words.fragment.H0) (G : Pack k Z.words.fragment.H0)
  {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))
  (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
  (D : Pack k A) (α : W.words.fragment.H0 ≃ₐ[k] A)
  (δ : Z.words.fragment.H0 ≃ₐ[k] A)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 7500


abbrev Subs := Submodule (Subring.center D.R) (HH D.chart.actions 3)

def line : Subs D :=
  Submodule.span (Subring.center D.R)
    {F.chart.phiStar D.chart α 3
      (classOf F.chart.actions 3 (fromCycle F.chart.actions (p.coefficients.cycle u₁)))}

theorem line_carrier :
    (line W F p u₁ D α : Set (HH D.chart.actions 3)) = marked W F p u₁ D α := by
  unfold marked Parameter.canonicalCyclic Parameter.phiStar
  rw [FixedPhi.transport_cyclic _ _ (centre_action _ 3)]
  ext z
  exact Submodule.mem_span_singleton

def move (β : A ≃ₐ[k] A) (X : Subs D) : Subs D :=
  letI : RingHomSurjective (D.chart.intrinsic D.chart β).change.centre.toRingHom :=
    ⟨(D.chart.intrinsic D.chart β).change.centre.surjective⟩
  X.map (FixedPhi.Ordinary.transport (D.chart.intrinsic D.chart β).change 3)

theorem move_carrier (β : A ≃ₐ[k] A) (X : Subs D) :
    (move D β X : Set (HH D.chart.actions 3)) = D.chart.phiStar D.chart β 3 '' X := rfl

def action : MulAction (A ≃ₐ[k] A) (Subs D) where
  smul := move D
  one_smul X := by
    apply SetLike.coe_injective
    change (move D AlgEquiv.refl X : Set (HH D.chart.actions 3)) = X
    rw [move_carrier]
    exact Set.image_congr (g:=id) (fun x _ => D.chart.phiStar_id 3 x) |>.trans (Set.image_id _)
  mul_smul a b X := by
    apply SetLike.coe_injective
    exact (D.chart.phiStar_image D.chart D.chart b a 3 X).symm

def family (X : Subs D) : Set (Subs D) :=
  letI := action D
  MulAction.orbit (A ≃ₐ[k] A) X

theorem move_line (β : A ≃ₐ[k] A) :
    move D β (line W F p u₁ D α) = line Z G q u₂ D δ ↔
    D.chart.phiStar D.chart β 3 '' marked W F p u₁ D α = marked Z G q u₂ D δ := by
  rw [←SetLike.coe_set_eq,move_carrier,line_carrier,line_carrier]

theorem in_family :
    line Z G q u₂ D δ ∈ family D (line W F p u₁ D α) ↔ Orbit W Z F G p q u₁ u₂ D α δ :=
  exists_congr fun β => move_line W Z F G p q u₁ u₂ D α δ β

end First
end HigherReconstruction.D5Contact.Formal.Geometry
