import HigherReconstruction.MoserCommonPencil

/-! Algebraic variation on the actual completed pencil, not just a matrix
pencil with the same endpoint ranks. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

def tangentValue {n : ℕ} (D : AugJetDerivation k X n) (P : WordSeries k X) :
    CyclicJet k X n :=
  cyclicProj k X n (D.toLin (polyJetLin k X n (cutPotential n P)))

theorem cutPotential_affine (n : ℕ) (W V : WordSeries k X) (t : k) :
    cutPotential n (completedPencil W V t) =
      (1-t) • cutPotential n W + t • cutPotential n V := by
  change (∑ i : Fin (n+1), ((1-t) • W.val + t • V.val) i.val) =
    (1-t) • (∑ i : Fin (n+1), W.val i.val) + t • (∑ i : Fin (n+1), V.val i.val)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]

theorem tangentValue_affine {n : ℕ} (D : AugJetDerivation k X n)
    (W V : WordSeries k X) (t : k) :
    tangentValue D (completedPencil W V t) =
      (1-t) • tangentValue D W + t • tangentValue D V := by
  simp only [tangentValue, cutPotential_affine, map_add, map_smul]

def pencilTangent {n : ℕ} [Fintype X] [DecidableEq X]
    (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val)
    (t : k) (D : AugJetDerivation k X n) : cyclicImageSubmodule n (wideIdeal W) :=
  ⟨tangentValue D (completedPencil W V t), pencil_tangent_le n W V t eq ⟨D,rfl⟩⟩

theorem pencilTangent_affine {n : ℕ} [Fintype X] [DecidableEq X]
    (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val)
    (t : k) (D : AugJetDerivation k X n) :
    pencilTangent W V eq t D =
      (1-t) • pencilTangent W V eq 0 D + t • pencilTangent W V eq 1 D := by
  apply Subtype.ext
  change tangentValue D (completedPencil W V t) =
    (1-t) • tangentValue D (completedPencil W V 0) +
      t • tangentValue D (completedPencil W V 1)
  rw [completedPencil_zero, completedPencil_one, tangentValue_affine]

theorem pencilTangent_endpoint_surj {n : ℕ} [Fintype X] [DecidableEq X]
    (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val) :
    Function.Surjective (pencilTangent (n:=n) W V eq 0) ∧
      Function.Surjective (pencilTangent (n:=n) W V eq 1) := by
  have e := pencil_endpoint_image n W V eq
  constructor
  · intro z
    have hz : z.val ∈ tangentSet n (completedPencil W V 0) := e.1.symm ▸ z.property
    obtain ⟨D,hD⟩ := hz
    exact ⟨D, Subtype.ext hD⟩
  · intro z
    have hz : z.val ∈ tangentSet n (completedPencil W V 1) := e.2.symm ▸ z.property
    obtain ⟨D,hD⟩ := hz
    exact ⟨D, Subtype.ext hD⟩

#print axioms tangentValue_affine
#print axioms pencilTangent_affine
#print axioms pencilTangent_endpoint_surj

end HigherReconstruction.Moser.InverseLimit
