import HigherReconstruction.ContactFormalLaw

/-! Contact integration on a nilpotent commutative jet algebra. The
scalar correction is a unit congruent to 1 and the coordinate change
induces the identity on every ideal-graded piece. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

def twisted (D : ℕ → Module.End k A) (b : ℕ → A) (i : ℕ) : Module.End k A :=
  D i + LinearMap.mulLeft k (b i)

omit [CharZero k] in
theorem twisted_leibniz (D : ℕ → Module.End k A) (b : ℕ → A)
    (h : ∀ i x y, D i (x*y) = D i x * y + x * D i y) :
    ∀ i x y, twisted D b i (x*y) = D i x * y + x * twisted D b i y := by
  intro i x y
  simp only [twisted, LinearMap.add_apply, LinearMap.mulLeft_apply, h, mul_add]
  ring

theorem contact_endpoint (I : Ideal A) (r d M : ℕ) (hr : I^(r+1) = ⊥)
    (D : ℕ → Module.End k A) (b v : ℕ → A)
    (hD : ∀ i x y, D i (x*y) = D i x * y + x * D i y)
    (hDd : ∀ i, d < i → D i = 0) (hbd : ∀ i, d < i → b i = 0)
    (hraise : ∀ i p x, x ∈ I^p → D i x ∈ I^(p+1))
    (hb : ∀ i, b i ∈ I)
    (hv : ∀ i, M < i → v i = 0)
    (ode : HigherReconstruction.Moser.FormalFlow.deriv (k:=k) v =
      binConv evalPair (twisted D b) v) :
    ∃ g : A ≃ₐ[k] A, ∃ u : Aˣ,
      (∀ p x, x ∈ I^p → g x - x ∈ I^(p+1)) ∧
      (u.val - 1 ∈ I) ∧
      g (valueAtOne v M) * u.val = v 0 := by
  let F : ℕ → Submodule k A := fun p => (I^p : Submodule A A).restrictScalars k
  let L := twisted D b
  let N := r*(d+1)
  have h0 : F 0 = ⊤ := by
    apply le_antisymm le_top
    intro x _
    change x ∈ I^0
    simp
  have hn : F (r+1) = ⊥ := by
    ext x
    change x ∈ I^(r+1) ↔ x = 0
    rw [hr, Submodule.mem_bot]
  have step : ∀ p, F (p+1) ≤ F p := fun p x hx =>
    Ideal.pow_le_pow_right (Nat.le_succ p) (show x ∈ I^(p+1) from hx)
  have hDA : ∀ i p x, x ∈ F p → D i x ∈ F (p+1) := hraise
  have hL : ∀ i x y, L i (x*y) = D i x * y + x * L i y := twisted_leibniz D b hD
  have hLd : ∀ i, d < i → L i = 0 := by
    intro i hi
    simp [L,twisted,hDd i hi,hbd i hi]
  have hLA : ∀ i p x, x ∈ F p → L i x ∈ F (p+1) := by
    intro i p x hx
    change D i x + b i * x ∈ I^(p+1)
    apply (I^(p+1)).add_mem (hraise i p x hx)
    rw [pow_succ']
    exact Ideal.mul_mem_mul (hb i) hx
  have fD : ∀ i, N < i → backward D i = 0 := backward_has_bound F h0 step D d hDd hDA r hn
  have fL : ∀ i, N < i → backward L i = 0 := backward_has_bound F h0 step L d hLd hLA r hn
  let G := endAt D N
  let H := endAt L N
  have gm : ∀ x y, G (x*y) = G x * G y := evaluated_twisted_law D D N N fD fD hD
  have hm : ∀ x y, H (x*y) = G x * H y := evaluated_twisted_law D L N N fD fL hL
  have gbij : Function.Bijective G := endAt_bijective F step D d hDd hDA N (r+1) h0 hn
  have g1 : G 1 = 1 := by
    obtain ⟨x,hx⟩ := gbij.surjective 1
    simpa [hx] using (gm 1 x).symm
  have hi : H 1 - 1 ∈ I := by
    have h := endAt_sub_id_raises F step L d hLd hLA N 0 1 (by rw [h0]; simp)
    change H 1 - 1 ∈ I^(0+1) at h
    simpa using h
  have unit : IsUnit (H 1) := by
    have hn' : IsNilpotent (H 1 - 1) := by
      refine ⟨r+1, ?_⟩
      have q := Ideal.pow_mem_pow hi (r+1)
      rwa [hr, Submodule.mem_bot] at q
    simpa using hn'.isUnit_one_add
  obtain ⟨u,hu⟩ := unit
  let g : A ≃ₐ[k] A := AlgEquiv.ofBijective (AlgHom.ofLinearMap G g1 gm) gbij
  refine ⟨g,u,?_,hu ▸ hi,?_⟩
  · intro p x hx
    exact endAt_sub_id_raises F step D d hDd hDA N p x hx
  · change G (valueAtOne v M) * u.val = v 0
    rw [hu, ← hm, mul_one]
    exact evaluated_transport L N M fL v hv ode

#print axioms contact_endpoint
end HigherReconstruction.ContactFormal
