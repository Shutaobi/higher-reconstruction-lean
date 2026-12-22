import HigherReconstruction.SCMono

/-!
# The coefficient normalization follows from the same affine Nullstellensatz input
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open MvPolynomial

theorem ninth_root (nul : AffineNullstellensatz k) : ∃ a : k, a^9 = 3 := by
  let p : MvPolynomial Unit k := X () ^ 9 - C 3
  let I := Ideal.span ({p} : Set (MvPolynomial Unit k))
  by_contra hn
  have hv : 1 ∈ vanishIdeal (zeroSet (I : Set (MvPolynomial Unit k))) := by
    apply mem_vanish.mpr
    intro v h
    have h' := h p (Ideal.mem_span_singleton_self p)
    rw [show p = X () ^ 9 - C 3 from rfl,map_sub,map_pow,eval_X,eval_C,sub_eq_zero] at h'
    exact False.elim (hn ⟨v (),h'⟩)
  rw [nul Unit I] at hv
  obtain ⟨n,hn⟩ := hv
  rw [one_pow] at hn
  let f := eval₂Hom (Polynomial.C : k →+* Polynomial k) (fun _ : Unit => Polynomial.X)
  have hd := map_dvd f (Ideal.mem_span_singleton.mp hn)
  change f (X () ^ 9 - C 3) ∣ f 1 at hd
  rw [map_one,map_sub,map_pow,eval₂Hom_X',eval₂Hom_C] at hd
  have ht := Polynomial.natDegree_le_of_dvd hd one_ne_zero
  rw [Polynomial.natDegree_X_pow_sub_C,Polynomial.natDegree_one] at ht
  omega

#print axioms ninth_root
end HigherReconstruction.PCDual.GZ.Jacobi.Single
