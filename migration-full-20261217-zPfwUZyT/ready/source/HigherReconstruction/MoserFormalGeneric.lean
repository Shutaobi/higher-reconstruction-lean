import HigherReconstruction.MoserJetChevalley
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! A formal point over any domain with a transcendental parameter makes
the actual rational affine parameter image dense. The only external
input here is affine Hilbert Nullstellensatz, stated for all ideals. -/

noncomputable section
namespace HigherReconstruction.Moser.AffineZariski

open Set MvPolynomial

variable {k A I : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable [Finite I]

-- Hilbert Nullstellensatz over an algebraically closed field, for any finite
-- affine coordinate set. An external theorem input, not a transporter hypothesis.
def RadicalVanishing (k I : Type*) [Field k] : Prop :=
  ∀ (J : Ideal (MvPolynomial I k)),
    vanishIdeal (zeroSet (J : Set (MvPolynomial I k))) = J.radical

omit [Finite I] in
theorem domain_vanish (nss : RadicalVanishing k I) (P : Set (MvPolynomial I k)) (z : I → A)
    (hz : ∀ p ∈ P, MvPolynomial.aeval z p = 0) (q : MvPolynomial I k)
    (h : ∀ x ∈ zeroSet P, MvPolynomial.eval x q = 0) : MvPolynomial.aeval z q = 0 := by
  have hm : q ∈ vanishIdeal (zeroSet ((Ideal.span P : Ideal (MvPolynomial I k)) : Set _)) := by
    apply mem_vanish.mpr
    intro x hx
    exact h x (fun p hp => hx p (Ideal.subset_span hp))
  rw [nss (Ideal.span P)] at hm
  have hp : Ideal.span P ≤ RingHom.ker ((MvPolynomial.aeval (R:=k) z).toRingHom) := by
    rw [Ideal.span_le]
    exact hz
  have hk := Ideal.radical_mono hp hm
  have hprime := RingHom.ker_isPrime ((MvPolynomial.aeval (R:=k) z).toRingHom)
  rw [hprime.radical] at hk
  exact hk

private theorem eval_same {L k : Type*} [Field k] (x : L → k) (p : MvPolynomial L k) :
    MvPolynomial.aeval x p = MvPolynomial.eval x p :=
  DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval (f:=x)) p

variable {J : Type*}

omit [Finite I] in
theorem domain_point_dense (nss : RadicalVanishing k I) (P : Set (MvPolynomial I k)) (z : I → A)
    (hz : ∀ p ∈ P, MvPolynomial.aeval z p = 0)
    (q : J → MvPolynomial I k)
    (ht : Function.Injective (MvPolynomial.aeval (R:=k) (fun j => MvPolynomial.aeval z (q j)))) :
    let f : (I → k) → J → k := fun a j => MvPolynomial.eval a (q j)
    @closure _ (affineTopology J k) (f '' zeroSet P) = Set.univ := by
  dsimp only
  letI : TopologicalSpace (J → k) := affineTopology J k
  let f : (I → k) → J → k := fun a j => MvPolynomial.eval a (q j)
  obtain ⟨R,hR⟩ := closed_iff.mp (isClosed_closure (s := f '' zeroSet P))
  have eq (x : I → k) :
       MvPolynomial.aeval (f x) = (MvPolynomial.aeval x).comp (MvPolynomial.aeval q) := by
    ext j
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    exact (eval_same x (q j)).symm
  have eqA : MvPolynomial.aeval (fun j => MvPolynomial.aeval z (q j)) =
      (MvPolynomial.aeval z).comp (MvPolynomial.aeval q) := by
    ext j
    simp
  have hr (p : MvPolynomial J k) (hp : p ∈ R) : p = 0 := by
    apply ht
    rw [map_zero, eqA, AlgHom.comp_apply]
    apply domain_vanish nss P z hz
    intro x hx
    have hf : f x ∈ zeroSet R := hR ▸ subset_closure (Set.mem_image_of_mem f hx)
    change MvPolynomial.eval x (MvPolynomial.aeval q p) = 0
    rw [← eval_same x, ← AlgHom.comp_apply, ← eq x, eval_same]
    exact hf p hp
  change closure (f '' zeroSet P) = Set.univ
  rw [← hR]
  exact Set.eq_univ_of_forall fun _ p hp => by rw [hr p hp, map_zero]

#print axioms domain_point_dense
end HigherReconstruction.Moser.AffineZariski

namespace HigherReconstruction.Moser.AffineZariski
open Set MvPolynomial
universe u
variable {k : Type u} [Field k]

theorem dense_polynomial_image_cofinite {I : Type} [Finite I]
    (ch : ChevalleyOpen k) (P : Set (MvPolynomial I k)) (q : MvPolynomial I k)
    (hn : (zeroSet P).Nonempty)
    (hd : @closure _ (affineTopology PUnit.{1} k)
      ((fun x (_ : PUnit.{1}) => MvPolynomial.eval x q) '' zeroSet P) = Set.univ) :
    {t : k | ¬ ∃ x ∈ zeroSet P, MvPolynomial.eval x q = t}.Finite := by
  let f : (I → k) → PUnit.{1} → k := fun x _ => MvPolynomial.eval x q
  obtain ⟨O, hoo, hon, hoi⟩ := ch I PUnit.{1} P (fun _ => q)
    (hn.image f)
  change (O ∩ @closure _ (affineTopology PUnit.{1} k) (f '' zeroSet P)).Nonempty at hon
  change O ∩ @closure _ (affineTopology PUnit.{1} k) (f '' zeroSet P) ⊆
    f '' zeroSet P at hoi
  change @closure _ (affineTopology PUnit.{1} k) (f '' zeroSet P) = Set.univ at hd
  rw [hd, Set.inter_univ] at hon hoi
  letI : TopologicalSpace (PUnit.{1} → k) := affineTopology PUnit.{1} k
  have hc : IsClosed Oᶜ := (show IsOpen O from hoo).isClosed_compl
  obtain ⟨R, hR⟩ := closed_iff.mp hc
  obtain ⟨a, ha⟩ := hon
  have ha' : a ∉ zeroSet R := by rwa [hR, Set.notMem_compl_iff]
  obtain ⟨r, hr, hne⟩ : ∃ r ∈ R, MvPolynomial.eval a r ≠ 0 := by
    by_contra! hh
    exact ha' hh
  let p := MvPolynomial.pUnitAlgEquiv k r
  have eval_eq (t : k) : p.eval t = MvPolynomial.eval (fun _ => t) r := by
    simpa only [Polynomial.eval₂_at_apply, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_const_pUnitAlgEquiv (f:=r) (φ:=RingHom.id k) (a:=t))
  have hp : p ≠ 0 := by
    intro h
    apply hne
    have e : (fun (_ : PUnit.{1}) => a PUnit.unit) = a := by funext i; cases i; rfl
    rw [← e, ← eval_eq, h, Polynomial.eval_zero]
  apply (Polynomial.finite_setOf_isRoot hp).subset
  intro t ht
  rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, eval_eq]
  apply (show (fun (_ : PUnit.{1}) => t) ∈ zeroSet R from ?_) r hr
  rw [hR]
  intro h
  obtain ⟨x,hx,he⟩ := hoi h
  exact ht ⟨x,hx,congrFun he PUnit.unit⟩

#print axioms dense_polynomial_image_cofinite
end HigherReconstruction.Moser.AffineZariski

namespace HigherReconstruction.Moser.AffineZariski
open Set MvPolynomial
open scoped PowerSeries
universe u
variable {k : Type u} [Field k]

theorem shifted_formal_point_injective (t : k) :
    Function.Injective (MvPolynomial.aeval (R:=k)
      (fun _ : PUnit.{1} => PowerSeries.C t + PowerSeries.X)) := by
  let E : MvPolynomial PUnit.{1} k ≃ₐ[k] Polynomial k := MvPolynomial.pUnitAlgEquiv k
  let P : Polynomial k →ₐ[k] Polynomial k :=
    Polynomial.aeval (Polynomial.X + Polynomial.C t)
  let C : Polynomial k →ₐ[k] PowerSeries k := Polynomial.coeToPowerSeries.algHom k
  have hp : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro f hf
    apply Polynomial.comp_X_add_C_eq_zero_iff.mp
    change f.comp (Polynomial.X + Polynomial.C t) = 0
    simpa [P, Polynomial.aeval_def, Polynomial.comp] using hf
  have hC : Function.Injective C := by
    intro a b hab
    apply Polynomial.coe_injective k
    simpa [C, Polynomial.coeToPowerSeries.algHom_apply] using hab
  have eq : MvPolynomial.aeval (fun _ : PUnit.{1} => PowerSeries.C t + PowerSeries.X) =
      C.comp (P.comp E.toAlgHom) := by
    ext i
    simp [E, P, C, MvPolynomial.pUnitAlgEquiv_apply, Polynomial.coeToPowerSeries.algHom_apply, add_comm]
  rw [eq]
  exact hC.comp (hp.comp E.injective)

theorem formal_parameter_cofinite {I : Type} [Finite I]
    (ch : ChevalleyOpen k) (nss : RadicalVanishing k I)
    (P : Set (MvPolynomial I k)) (q : MvPolynomial I k)
    (z : I → PowerSeries k) (t : k)
    (hz : ∀ p ∈ P, MvPolynomial.aeval z p = 0)
    (ht : MvPolynomial.aeval z q = PowerSeries.C t + PowerSeries.X) :
    {v : k | ¬ ∃ x ∈ zeroSet P, MvPolynomial.eval x q = v}.Finite := by
  have eq : Function.Injective (MvPolynomial.aeval (R:=k) (fun _ : PUnit.{1} => MvPolynomial.aeval z q)) :=
    ht.symm ▸ shifted_formal_point_injective t
  have hd := domain_point_dense nss P z hz (fun _ : PUnit.{1} => q) eq
  apply dense_polynomial_image_cofinite ch P q _ hd
  by_contra h
  have he := Set.not_nonempty_iff_eq_empty.mp h
  letI : TopologicalSpace (PUnit.{1} → k) := affineTopology PUnit.{1} k
  dsimp only at hd
  rw [he, Set.image_empty, closure_empty] at hd
  exact Set.empty_ne_univ hd

#print axioms formal_parameter_cofinite
end HigherReconstruction.Moser.AffineZariski
