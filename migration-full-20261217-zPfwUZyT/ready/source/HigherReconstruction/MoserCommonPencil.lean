import HigherReconstruction.MoserCompletedTangent

/-! The actual tangent-range conditions for the common-Jacobian pencil:
containment along the whole pencil, equality at the endpoints, and
membership of its actual velocity. No orbit or flow premise here. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]

def completedPencil (W V : WordSeries k X) (t : k) : WordSeries k X :=
  fAdd (fScale (1-t) W) (fScale t V)

omit [Fintype X] [DecidableEq X] in
@[simp] theorem completedPencil_zero (W V : WordSeries k X) :
    completedPencil W V 0 = W := by
  apply Subtype.ext
  simp [completedPencil, fAdd, fScale]

omit [Fintype X] [DecidableEq X] in
@[simp] theorem completedPencil_one (W V : WordSeries k X) :
    completedPencil W V 1 = V := by
  apply Subtype.ext
  simp [completedPencil, fAdd, fScale]

omit [Fintype X] in
theorem completedPencil_deriv (W V : WordSeries k X) (t : k) (i : X) :
    dCyc wOne i (completedPencil W V t).val =
      (1-t) • dCyc wOne i W.val + t • dCyc wOne i V.val := by
  funext d
  simp only [dCyc, completedPencil, fAdd, fScale, Pi.add_apply, Pi.smul_apply, map_add, map_smul]

omit [Fintype X] in
theorem jac_pencil_le (W V : WordSeries k X) (t : k)
    (eq : jac wOne W.val = jac wOne V.val) :
    jac wOne (completedPencil W V t).val ≤ jac wOne W.val := by
  apply jac_le (jac_closed wOne W.val)
  intro i
  rw [completedPencil_deriv]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (jac_contains W.property i)
  · rw [eq]
    exact Submodule.smul_mem _ _ (jac_contains V.property i)

omit [Fintype X] [DecidableEq X] in
theorem augmentation_product_mono {I J : Submodule k (Series k X)} (h : I ≤ J) :
    nI wOne I ≤ nI wOne J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,ha,ha0,hb,rfl⟩
  exact Submodule.subset_span ⟨a,b,ha,ha0,h hb,rfl⟩

omit [Fintype X] [DecidableEq X] in
theorem cyclicImage_mono (n : ℕ) {I J : Submodule k (Series k X)} (h : I ≤ J) :
    cyclicImage n I ⊆ cyclicImage n J := by
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨P,h hP,rfl⟩

def tangentSet (n : ℕ) (P : WordSeries k X) : Set (CyclicJet k X n) :=
  Set.range (fun D : AugJetDerivation k X n =>
    cyclicProj k X n (D.toLin (polyJetLin k X n (cutPotential n P))))

theorem pencil_tangent_le (n : ℕ) (W V : WordSeries k X) (t : k)
    (eq : jac wOne W.val = jac wOne V.val) :
    tangentSet n (completedPencil W V t) ⊆ cyclicImage n (wideIdeal W) := by
  rw [tangentSet, actual_tangent_completed]
  exact cyclicImage_mono n (augmentation_product_mono (jac_pencil_le W V t eq))

theorem pencil_endpoint_image (n : ℕ) (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) :
    tangentSet n (completedPencil W V 0) = cyclicImage n (wideIdeal W) ∧
      tangentSet n (completedPencil W V 1) = cyclicImage n (wideIdeal W) := by
  rw [completedPencil_zero, completedPencil_one]
  constructor
  · exact actual_tangent_completed n W
  · rw [tangentSet, actual_tangent_completed, wideIdeal, wideIdeal, eq]

omit [Fintype X] [DecidableEq X] in
def velocity (W V : WordSeries k X) : WordSeries k X :=
  ⟨V.val-W.val,V.property.sub W.property⟩

theorem pencil_velocity_image (n : ℕ) (W V : WordSeries k X)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val)) :
    jetLog n (velocity W V) ∈ cyclicImage n (wideIdeal W) := by
  obtain ⟨Q,hQ,e⟩ := mem
  have hI := (jac_closed wOne W.val).graded
  have hQ' : Graded wOne Q := nI_graded hI hQ
  have hv : Graded wOne (V.val-W.val) := (velocity W V).property
  have eq := (cyclic_iff_all (w := wOne) (fun _ => Nat.zero_lt_succ 0) hv hQ').mpr e
  refine ⟨⟨Q,hQ'⟩,hQ,?_⟩
  apply (cyclicProj_eq_iff _ _).mpr
  intro d
  exact (eq d.val).symm

#print axioms jac_pencil_le
#print axioms pencil_tangent_le
#print axioms pencil_endpoint_image
#print axioms pencil_velocity_image

end HigherReconstruction.Moser.InverseLimit
