import HigherReconstruction.PeifferStable
import HigherReconstruction.PeifferAcyclic
import Mathlib.RingTheory.Jacobson.Radical

/-! # Zero ordinary quotient and the absence of free summands

If the image of a scalar-valued functional contains a unit, normalize a
preimage and split T off. Thus every finite-free factorization maps into
mM. In the zero case we prove M=0 directly by Nakayama without an extra
projectives-are-free assumption and identify Λ via its scalar map.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

open IsLocalRing
namespace Standard

variable [IsLocalRing T]

theorem functional (h : IsEmpty (Corner T M)) (f : M →ₗ[T] T) (x : M) :
    f x ∈ maximalIdeal T := by
  by_contra n
  obtain ⟨c,hc⟩ := (notMem_maximalIdeal.mp n).exists_left_inv
  apply h.false
  refine ⟨f,(LinearMap.id : T →ₗ[T] T).smulRight (c • x),fun t => ?_⟩
  change f (t • c • x) = t
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,hc,mul_one]

theorem through_radical (h : IsEmpty (Corner T M)) {z : Module.End T M} (e : Through z)
    (x : M) : z x ∈ maximalIdeal T • (⊤ : Submodule T M) := by
  obtain ⟨ι,_,f,v,hf⟩ := e
  rw [← hf]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (functional h (f i) x) (Submodule.mem_top : v i ∈ (⊤ : Submodule T M))

theorem vanishes [Module.Finite T M] (h : IsEmpty (Corner T M)) (e : Through (1 : Module.End T M)) :
    Subsingleton M := by
  have top : (⊤ : Submodule T M) = ⊥ := by
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    rw [← Ideal.jacobson_bot,jacobson_eq_maximalIdeal _ bot_ne_top]
    exact fun x _ => through_radical h e x
  have he : ∀ x : M, x = 0 := fun x => (Submodule.mem_bot T).mp
    (show x ∈ (⊥ : Submodule T M) by rw [← top]; exact Submodule.mem_top)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

variable (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

omit [IsLocalRing T] in
theorem id_iff : Subsingleton ((C T M).A k) ↔ ViaFree (1 : Module.End T M) := by
  rw [← kernel_iff _ ((C T M).laws k),map_one]
  exact ⟨fun h => h.elim _ _,fun h => subsingleton_of_zero_eq_one h.symm⟩

theorem zero_iff [Module.Finite T M] (h : IsEmpty (Corner T M)) :
    Subsingleton ((C T M).A k) ↔ Subsingleton M := by
  rw [id_iff,← through_iff]
  refine ⟨vanishes h,fun hM => ?_⟩
  rw [show (1 : Module.End T M) = 0 by ext x; exact hM.elim _ _]
  exact Through.zero

theorem nonzero [Module.Finite T M] [Nontrivial M] (h : IsEmpty (Corner T M)) :
    Nontrivial ((C T M).A k) := by
  rcases subsingleton_or_nontrivial ((C T M).A k) with e|e
  · exact False.elim (not_subsingleton M ((zero_iff k h).mp e))
  · exact e

omit [IsLocalRing T] in
def scalarEquiv [Subsingleton M] : T ≃ₐ[k] Module.End T (T × M) := by
  let f := IsScalarTower.toAlgHom k T (Module.End T (T × M))
  refine AlgEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y e
    have h : x * 1 = y * 1 := congrArg (fun u : Module.End T (T × M) => (u (1,0)).1) e
    simpa only [mul_one] using h
  · intro u
    refine ⟨(u (1,0)).1,?_⟩
    apply LinearMap.ext; rintro ⟨t,x⟩; apply Prod.ext
    · change (u (1,0)).1 * t = (u (t,x)).1
      have eq : (t,x) = t • ((1:T),(0:M)) :=
        Prod.ext (mul_one t).symm (Subsingleton.elim _ _)
      rw [eq,map_smul]
      exact mul_comm _ _
    · exact Subsingleton.elim _ _

def endEquiv [Module.Finite T M] (h : IsEmpty (Corner T M))
    [z : Subsingleton ((C T M).A k)] : T ≃ₐ[k] Module.End T (T × M) :=
  letI := (zero_iff k h).mp z
  scalarEquiv k

#print axioms id_iff
#print axioms zero_iff
#print axioms endEquiv
end Standard
end HigherReconstruction.FiniteQuotient

