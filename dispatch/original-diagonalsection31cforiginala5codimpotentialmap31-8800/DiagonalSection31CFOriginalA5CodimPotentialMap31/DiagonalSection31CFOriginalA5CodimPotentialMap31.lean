import HigherReconstruction.DiagonalSection31CFOriginalA5CodimLocalPrimitiveWedge31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Ordered local primitive map for the original A.5 exterior form.
Its target is the coordinate space with literally one real slot for
each enumerated original arc. The recorded wedge coefficient is the
pullback of the constant ordered coordinate determinant, before any
claim about exterior differentiation or complete Stokes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology FaceCensus

variable {b n : ℕ} {G : Codim b n}

private theorem cf31A5OriginalPrimitiveMap_derivative31
    (a : ↥G.arcs → Chart ℝ b n → ℝ) (arcs : Fin G.arcs.card ≃ ↥G.arcs)
    (x : Chart ℝ b n) (h : ∀ e, DifferentiableAt ℝ (a e) x)
    (i : Fin G.arcs.card) (v : Chart ℝ b n) :
    fderiv ℝ (fun y j => a (arcs j) y) x v i = fderiv ℝ (a (arcs i)) x v := by
  let f : Chart ℝ b n → Fin G.arcs.card → ℝ := fun y j => a (arcs j) y
  let L : Chart ℝ b n →L[ℝ] (Fin G.arcs.card → ℝ) :=
    ContinuousLinearMap.pi (fun j => fderiv ℝ (a (arcs j)) x)
  have hF : HasFDerivAt f L x := hasFDerivAt_pi.mpr (fun j => (h (arcs j)).hasFDerivAt)
  change fderiv ℝ f x v i = _
  rw [hF.fderiv]
  rfl

theorem cf31A5OriginalCodimLocalOrderedPotentialMap31 (O E : Set (Chart ℝ b n)) (hO : IsOpen O)
    (x : Chart ℝ b n) (hx : x ∈ O) (hE : x ∈ E)
    (Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ e, ContDiffOn ℝ 2 (Θ e) O)
    (unit : ∀ (e : ↥G.arcs) (y : E), radius (Θ e y.val) = 1)
    (arcs : Fin G.arcs.card ≃ ↥G.arcs) :
    ∃ (V : Set (Chart ℝ b n)) (f : Chart ℝ b n → Fin G.arcs.card → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ContDiffAt ℝ 2 f x ∧
      ∀ (y : E) (_ : y.val ∈ V) (v : Fin G.arcs.card → Chart ℝ b n),
        (Matrix.of fun (j i : Fin G.arcs.card) => fderiv ℝ f y.val (v j) i).det =
          (Matrix.of fun (j i : Fin G.arcs.card) => cf31CircleForm (Θ (arcs i) y.val)
            (fderiv ℝ (Θ (arcs i)) y.val (v j)) / (2*Real.pi)).det := by
  obtain ⟨V,a,hV,hxV,hVO,ha,read⟩ :=
    cf31OriginalA5CodimLocalPrimitiveWedge31 O E hO x hx hE Θ hΘ unit arcs
  let f : Chart ℝ b n → Fin G.arcs.card → ℝ := fun y j => a (arcs j) y
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_pi.mpr (fun j => ha (arcs j))
  -- Shrink once more so that every primitive has a Frechet differential
  -- at each evaluated point, not just at the reference center.
  have hN (e : ↥G.arcs) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (a e) y :=
    (ha e).eventually (by norm_num)
  have hn : ∀ᶠ y in 𝓝 x, ∀ e, ContDiffAt ℝ 2 (a e) y :=
    Filter.eventually_all.mpr hN
  obtain ⟨W,hW,hWopen,hxW⟩ := mem_nhds_iff.mp hn
  refine ⟨V ∩ W,f,hV.inter hWopen,⟨hxV,hxW⟩,fun _ hy => hVO hy.1,hf,?_⟩
  intro y hy v
  have h : ∀ e, DifferentiableAt ℝ (a e) y.val :=
    fun e => (hW hy.2 e).differentiableAt (by norm_num)
  calc
    _ = (Matrix.of fun (j i : Fin G.arcs.card) => fderiv ℝ (a (arcs i)) y.val (v j)).det := by
      apply congrArg Matrix.det
      ext j i
      exact cf31A5OriginalPrimitiveMap_derivative31 a arcs y.val h i (v j)
    _ = _ := read y hy.1 v

#print axioms cf31A5OriginalCodimLocalOrderedPotentialMap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
