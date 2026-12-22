import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhaseLocal31
import HigherReconstruction.DiagonalSection31CFOriginalA5AngularC2Primitive31

/-! All arcs of one original codimension-one graph on a given corner
chart have simultaneous C² scalar primitives after one finite shrink.
The ordered wedge is then the determinant of their gradients.
The normalization 2π occurs once per original arc, without padding.
No top-dimensional boundary-null argument replaces oriented Stokes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology FaceCensus

variable {b n : ℕ} {G : Codim b n}

private theorem cf31OriginalA5ArcPrimitivesTogether31
    (O E : Set (Chart ℝ b n)) (hO : IsOpen O)
    (x : Chart ℝ b n) (hx : x ∈ O) (hE : x ∈ E)
    (Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ e, ContDiffOn ℝ 2 (Θ e) O)
    (unit : ∀ (e : ↥G.arcs) (y : E), radius (Θ e y.val) = 1) :
    ∃ (V : Set (Chart ℝ b n)) (a : ↥G.arcs → Chart ℝ b n → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ (∀ e, ContDiffAt ℝ 2 (a e) x) ∧
      ∀ (y : E) (_ : y.val ∈ V) (e : ↥G.arcs) (v : Chart ℝ b n),
        fderiv ℝ (a e) y.val v =
          cf31CircleForm (Θ e y.val) (fderiv ℝ (Θ e) y.val v) / (2*Real.pi) := by
  classical
  have base (e : ↥G.arcs) := cf31OriginalA5Circle_hasLocalC2Primitive31
    ((hΘ e).contDiffAt (hO.mem_nhds hx)) (unit e ⟨x,hE⟩)
  let a (e : ↥G.arcs) := Classical.choose (base e)
  have ha (e : ↥G.arcs) := Classical.choose_spec (base e)
  have nb (e : ↥G.arcs) : ∃ V : Set (Chart ℝ b n), IsOpen V ∧ x ∈ V ∧
      ∀ (y : Chart ℝ b n) (_ : y ∈ V), radius (Θ e y) = 1 →
        ∀ (L : Chart ℝ b n →L[ℝ] (ℝ × ℝ)), HasFDerivAt (Θ e) L y →
          ∀ v, fderiv ℝ (a e) y v = cf31CircleForm (Θ e y) (L v) / (2*Real.pi) := by
    obtain ⟨V,hV,hO',hx'⟩ := mem_nhds_iff.mp (ha e).2
    exact ⟨V,hO',hx',fun _ hy => hV hy⟩
  let Vc (e : ↥G.arcs) := Classical.choose (nb e)
  have hc (e : ↥G.arcs) := Classical.choose_spec (nb e)
  let V := O ∩ ⋂ e, Vc e
  have hV : IsOpen V := hO.inter (isOpen_iInter_of_finite (fun e => (hc e).1))
  have hxV : x ∈ V := ⟨hx,Set.mem_iInter.mpr (fun e => (hc e).2.1)⟩
  refine ⟨V,a,hV,hxV,Set.inter_subset_left,(fun e => (ha e).1),?_⟩
  intro y hy e v
  have hye : y.val ∈ Vc e := Set.mem_iInter.mp hy.2 e
  have hD : DifferentiableAt ℝ (Θ e) y.val :=
    ((hΘ e).contDiffAt (hO.mem_nhds hy.1)).differentiableAt (by norm_num)
  exact (hc e).2.2 y.val hye (unit e y) _ hD.hasFDerivAt v

theorem cf31OriginalA5CodimLocalPrimitiveWedge31
    (O E : Set (Chart ℝ b n)) (hO : IsOpen O)
    (x : Chart ℝ b n) (hx : x ∈ O) (hE : x ∈ E)
    (Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ e, ContDiffOn ℝ 2 (Θ e) O)
    (unit : ∀ (e : ↥G.arcs) (y : E), radius (Θ e y.val) = 1)
    (arcs : Fin G.arcs.card ≃ ↥G.arcs) :
    ∃ (V : Set (Chart ℝ b n)) (a : ↥G.arcs → Chart ℝ b n → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ (∀ e, ContDiffAt ℝ 2 (a e) x) ∧
      ∀ (y : E) (_ : y.val ∈ V) (v : Fin G.arcs.card → Chart ℝ b n),
        (Matrix.of fun (j i : Fin G.arcs.card) => fderiv ℝ (a (arcs i)) y.val (v j)).det =
          (Matrix.of fun (j i : Fin G.arcs.card) => cf31CircleForm (Θ (arcs i) y.val)
            (fderiv ℝ (Θ (arcs i)) y.val (v j)) / (2*Real.pi)).det := by
  obtain ⟨V,a,hV,hxV,hsub,ha,read⟩ := cf31OriginalA5ArcPrimitivesTogether31 O E hO x hx hE Θ hΘ unit
  refine ⟨V,a,hV,hxV,hsub,ha,?_⟩
  intro y hy v
  apply congrArg Matrix.det
  ext j i
  exact read y hy (arcs i) (v j)

#print axioms cf31OriginalA5CodimLocalPrimitiveWedge31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
