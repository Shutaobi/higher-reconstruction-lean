import HigherReconstruction.FSFinite
import HigherReconstruction.FREquiv

/-!
# Converting parameter jets and affine jets into one topological algebra isomorphism
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Submodule
universe u
variable {R P : Type u} [CommRing R] [CommRing P]
  {A B E : Type u} [Ring A] [Ring B] [Ring E] [Algebra R A] [Algebra P E]
  {I : Ideal R} {J : Ideal P} {f : B →+* A} {g : B →+* E}


variable {B₀ : Type u} [Ring B₀] [Algebra R B₀]
  {S : Type u} [CommRing S] [Algebra S B₀] {L : Ideal S}
  {b : Weyl.Vec R} {D : Diagram b B₀} {ψ : B₀ →+* E}

/-- Two-sided continuity is expressed with actual powers of scalar ideals. -/
def Matched (I : Ideal R) (A : Type u) [Ring A] [Algebra R A] (J : Ideal P)
    (E : Type u) [Ring E] [Algebra P E] (d : ℕ) (Φ : E ≃+* A) : Prop :=
  (∀ (n : ℕ) x, x ∈ scalar (J^(d*n)) E → Φ x ∈ scalar (I^n) A) ∧
  (∀ (n : ℕ) y, y ∈ scalar (I^n) A → Φ.symm y ∈ scalar (J^n) E)

theorem identify [IsAdicComplete J E] [IsAdicComplete I (Moment.A I b)]
    (p : Presented D) (hb : ∀ i, b i ∈ I)
    (dense : DenseImage J ψ)
    (strict : ∀ n : ℕ, ∀ x, ψ x ∈ scalar (J^n) E ↔ x ∈ scalar (L^n) B₀)
    (small : ∀ n : ℕ, scalar (I^n) B₀ ≤ scalar (L^n) B₀)
    {d : ℕ} (hd : 0 < d)
    (large : ∀ n : ℕ, scalar (L^(d*n)) B₀ ≤ scalar (I^n) B₀) :
    ∃ Φ : E ≃+* Moment.A I b,
      (∀ x, Φ (ψ x) = p.toSeries I x) ∧ Matched I _ J _ d Φ := by
  let φ := (p.toSeries I).toRingHom
  have cf : Control J ψ I φ d :=
    ⟨hd,fun n x hx => (p.reflects hb n x).mpr (large n ((strict _ _).mp hx))⟩
  have cg : Control I φ J ψ 1 := by
    refine ⟨by decide,fun n x hx => (strict _ _).mpr (small n ((p.reflects hb n x).mp ?_))⟩
    rwa [one_mul] at hx
  obtain ⟨Φ,hΦ,cl⟩ := same dense (show DenseImage I φ from p.dense hb) cf cg
  refine ⟨Φ,hΦ,fun n x hx => continuous_order cf (cl x) n hx,?_⟩
  intro n y hy
  have c := (cl (Φ.symm y)).flip
  rw [RingEquiv.apply_symm_apply] at c
  apply continuous_order cg c
  rwa [one_mul]

#print axioms identify
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

