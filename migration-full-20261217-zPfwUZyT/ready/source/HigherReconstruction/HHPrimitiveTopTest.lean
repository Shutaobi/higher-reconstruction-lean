import HigherReconstruction.HHPrimitiveCentral

/-!
# §4: a concrete simple-quotient test for top surjectivity

Rather than assuming separation on the right radical quotient, use
the central ring acting on the left. A proper range remains proper
after adjoining IV by Nakayama; any maximal bimodule containing it
then gives a nonzero *finite-dimensional* simple quotient. No right
finite-generation hypothesis and no equality of the two C-actions.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open Module
open scoped Pointwise TensorProduct
universe u
variable {k C B R U V : Type u} [Field k] [CommRing C] [Algebra k C] [IsNoetherianRing C]
  [Ring B] [Algebra k B] [Algebra C B] [AddCommGroup U] [AddCommGroup V]
  [Module k V]

section Quotient
variable [Module B V] [IsScalarTower k B V] [Module C V] [IsScalarTower k C V]
  [IsScalarTower C B V] [Module.Finite C V]
  (I : Ideal C) [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)

omit [IsNoetherianRing C] in
include hI in
theorem proper_after_reduction (N : Submodule B V) (proper : N ≠ ⊤) :
    N ⊔ power B V I 1 ≠ ⊤ := by
  intro eq
  have cover : (⊤ : Submodule C V) ≤ N.restrictScalars C ⊔ I • (⊤ : Submodule C V) := by
    intro x _
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
      (show x ∈ N ⊔ power B V I 1 from eq.symm ▸ Submodule.mem_top)
    change b ∈ I ^ 1 • (⊤ : Submodule C V) at hb
    rw [pow_one] at hb
    exact Submodule.mem_sup.mpr ⟨a,ha,b,hb,e⟩
  let P := N.restrictScalars C
  rw [Ideal.jacobson_bot] at hI
  have hzero : (⊤ : Submodule C (V ⧸ P)) = ⊥ := by
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    intro x _
    obtain ⟨v,rfl⟩ := P.mkQ_surjective x
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (cover (show v ∈ (⊤ : Submodule C V) from Submodule.mem_top))
    have ha' : P.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ha
    rw [← e, map_add, ha',zero_add]
    have hb' : P.mkQ b ∈ (I • (⊤ : Submodule C V)).map P.mkQ := ⟨b,hb,rfl⟩
    rw [Submodule.map_smul'',Submodule.map_top, P.range_mkQ] at hb'
    exact Submodule.smul_mono hI le_rfl hb'
  apply proper
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero P).mp ((Submodule.eq_bot_iff _).mp hzero _ Submodule.mem_top)

include hI in
/-- The separator is an actual quotient by a maximal submodule.
Its finite dimension follows by factoring the first central jet. -/
theorem finite_separator (N : Submodule B V) (proper : N ≠ ⊤) :
    ∃ P : Submodule B V, N ≤ P ∧ IsSimpleModule B (V ⧸ P) ∧
      FiniteDimensional k (V ⧸ P) := by
  letI : IsNoetherian B V := isNoetherian_of_tower C inferInstance
  obtain ⟨P,hP,le⟩ := (eq_top_or_exists_le_coatom (N ⊔ power B V I 1)).resolve_left
    (proper_after_reduction I hI N proper)
  obtain ⟨hn,hj⟩ := sup_le_iff.mp le
  letI := finite_jet (k := k) B V I 1
  refine ⟨P, hn, isSimpleModule_iff_isCoatom.mpr hP, ?_⟩
  exact Module.Finite.of_surjective ((Submodule.factor hj).restrictScalars k)
    (Submodule.factor_surjective hj)

variable [Module B U]
include hI in
theorem onto_of_simple_test (f : U →ₗ[B] V)
    (test : ∀ (T : Type u) [AddCommGroup T] [Module k T] [Module B T] [IsScalarTower k B T]
      [FiniteDimensional k T] [IsSimpleModule B T] (e : V →ₗ[B] T), e.comp f = 0 → e = 0) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  by_contra h
  obtain ⟨P,hP,hs,hk⟩ := finite_separator (k := k) I hI _ h
  have comp : P.mkQ.comp f = 0 := LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero P).mpr (hP (LinearMap.mem_range_self _ x))
  have zero := test (V ⧸ P) P.mkQ comp
  letI := IsSimpleModule.nontrivial B (V ⧸ P)
  obtain ⟨t,ht⟩ := exists_ne (0 : V ⧸ P)
  obtain ⟨x,rfl⟩ := P.mkQ_surjective t
  exact ht (LinearMap.congr_fun zero x)

end Quotient

variable [Ring R] [Algebra k R] [Algebra C R] [IsScalarTower k C R] [Module.Finite C R]
  [Module (Env k R) U] [Module (Env k R) V] [IsScalarTower k (Env k R) V]
  (I : Ideal C) (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (C ⧸ I)))
  (finite : letI := leftModule k R V; Module.Finite R V)
  {ι : Type u} {F : ι → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module (Env k R) (F i)]

include hI residue finite in
theorem onto_of_representatives (f : U →ₗ[Env k R] V)
    (covers : ∀ (T : Type u) [AddCommGroup T] [Module k T] [Module (Env k R) T]
      [IsScalarTower k (Env k R) T] [FiniteDimensional k T] [IsSimpleModule (Env k R) T],
      ∃ i, Nonempty (T ≃ₗ[Env k R] F i))
    (test : ∀ i (e : V →ₗ[Env k R] F i), e.comp f = 0 → e = 0) :
    Function.Surjective f := by
  obtain ⟨m,tk,_,fm,te⟩ := central_data k R C V finite
  letI := finite_residue k C I residue
  apply onto_of_simple_test (k := k) I hI f
  intro T _ _ _ _ _ _ e he
  obtain ⟨i,⟨E⟩⟩ := covers T
  have h := test i (E.toLinearMap.comp e) (by rw [LinearMap.comp_assoc,he,LinearMap.comp_zero])
  exact LinearMap.ext fun v => E.injective ((LinearMap.congr_fun h v).trans E.map_zero.symm)

#print axioms proper_after_reduction
#print axioms finite_separator
#print axioms onto_of_simple_test
#print axioms onto_of_representatives
end HigherReconstruction.HHPrimitive

