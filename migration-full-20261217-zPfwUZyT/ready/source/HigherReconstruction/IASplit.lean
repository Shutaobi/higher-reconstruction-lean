import HigherReconstruction.IACut
import HigherReconstruction.IANear

/-!
# A regular finite module is projective if its actual central fibre is projective
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 22000
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {t : R} {ρ : A →+* B}


namespace Cut
variable {V : Type u} [AddCommGroup V] [Module B V] {n : ℕ}
    [Module R M] [IsScalarTower R A M] (h : Cut t ρ)
    (q : M →ₛₗ[ρ] V) (ker : ∀ a, q a = 0 ↔ ∃ b, t • b = a)
    (p : (Fin n → A) →ₗ[A] M) (onto : Function.Surjective p)

include h ker onto
theorem retract_mod (surj : Function.Surjective q) [Module.Projective B V] :
    ∃ b : (Fin n → A) →ₗ[A] LinearMap.ker p,
      ∀ x : LinearMap.ker p, cols ρ n (b x.val).val = cols ρ n x.val := by
  obtain ⟨u,hu⟩ := descend (q.comp p)
  have ep : Function.Surjective u := by
    intro y
    obtain ⟨x,hx⟩ := (surj.comp onto) y
    exact ⟨_,(hu x).trans hx⟩
  obtain ⟨s,hs⟩ := Module.projective_lifting_property u LinearMap.id ep
  let v : (Fin n → A) →ₛₗ[ρ] (Fin n → B) := cols ρ n - s.comp (q.comp p)
  let r := (cols ρ n).comp (LinearMap.ker p).subtype
  have hv (x : Fin n → A) : ∃ y, r y = v x := by
    obtain ⟨y,hy⟩ := h.onto_cols (s (q (p x)))
    have hz : q (p (x-y)) = 0 := by
      rw [map_sub,map_sub,←show u (cols ρ n y) = q (p y) from hu y,hy]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs _).symm
    obtain ⟨a,ha⟩ := (ker _).mp hz
    obtain ⟨b,hb⟩ := onto a
    have hk : p (x-y-t • b) = 0 := by
      rw [map_sub,p.map_smul_of_tower,hb,ha,sub_self]
    refine ⟨⟨x-y-t • b,hk⟩,?_⟩
    change cols ρ n (x-y-t • b) = cols ρ n x - s (q (p x))
    rw [map_sub,map_sub,hy,(h.ker_cols (t • b)).mpr ⟨b,rfl⟩,sub_zero]
  obtain ⟨b,hb⟩ := lift_columns r v hv
  refine ⟨b,fun x => (hb x.val).trans ?_⟩
  change cols ρ n x.val - s (q (p x.val)) = cols ρ n x.val
  rw [show p x.val = 0 from x.property,map_zero,map_zero,sub_zero]

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R A]

theorem lifts (ht : t ∈ maximalIdeal R) (reg : ∀ a : M, t • a = 0 → a = 0)
    (surj : Function.Surjective q) [Module.Projective B V] : Module.Projective A M := by
  let L := LinearMap.ker p
  haveI : Module.Finite R L :=
    Module.Finite.of_injective (L.subtype.restrictScalars R) L.subtype_injective
  obtain ⟨b,hb⟩ := h.retract_mod q ker p onto surj
  let φ := b.comp L.subtype
  have near (x : L) : ∃ y, t • y = x - φ x := by
    have z : cols ρ n (x.val - (b x.val).val) = 0 := by rw [map_sub,hb,sub_self]
    obtain ⟨a,ha⟩ := (h.ker_cols _).mp z
    have e : t • p a = 0 := by
      rw [←p.map_smul_of_tower,ha,map_sub,show p x.val = 0 from x.property,
        show p (b x.val).val = 0 from (b x.val).property,sub_self]
    exact ⟨⟨a,reg _ e⟩,Subtype.ext ha⟩
  let e := LinearEquiv.ofBijective φ (near_identity ht φ near)
  apply Embedding.projective_of_split_kernel p onto
  intro f
  exact ⟨f.comp (e.symm.toLinearMap.comp b),fun x => congrArg f (e.symm_apply_apply x)⟩

#print axioms retract_mod
#print axioms lifts
end Cut

end HigherReconstruction.FiniteQuotient.Central

