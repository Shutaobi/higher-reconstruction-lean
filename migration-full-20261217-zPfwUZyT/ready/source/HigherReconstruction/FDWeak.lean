import HigherReconstruction.FCBound

/-!
# Weak regularity modulo the preceding ideal, lists written last element first
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
open scoped Pointwise

def ideal : List S → Ideal S
  | [] => ⊥
  | x :: l => ideal l ⊔ Ideal.span {x}

abbrev part (l : List S) (M : Type u) [AddCommGroup M] [Module S M] :=
  ideal l • (⊤ : Submodule S M)

def Weak (M : Type u) [AddCommGroup M] [Module S M] : List S → Prop
  | [] => True
  | x :: l => Weak M l ∧ ∀ y : M, x • y ∈ part l M → y ∈ part l M

theorem nil (y : M) : y ∈ part ([] : List S) M ↔ y=0 := by
  rw [part,ideal,Submodule.bot_smul,Submodule.mem_bot]

theorem cons (x : S) (l : List S) (y : M) :
    y ∈ part (x::l) M ↔ ∃ z ∈ part l M, ∃ u : M, z + x • u = y := by
  rw [part,ideal,Submodule.sup_smul,Submodule.ideal_span_singleton_smul,Submodule.mem_sup]
  constructor
  · rintro ⟨z,hz,w,hw,rfl⟩
    obtain ⟨u,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    exact ⟨z,hz,u,rfl⟩
  · rintro ⟨z,hz,u,rfl⟩
    exact ⟨z,hz,_,(Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨u,Submodule.mem_top,rfl⟩,rfl⟩

theorem maps (l : List S) (f : M →ₗ[S] N) {x : M} (h : x ∈ part l M) :
    f x ∈ part l N := by
  exact Submodule.smul_induction_on (p:=fun x => f x ∈ part l N) h
    (fun a ha z _ => by dsimp only;rw [map_smul];exact Submodule.smul_mem_smul ha Submodule.mem_top)
    (fun x y hx hy => by dsimp only;rw [map_add];exact Submodule.add_mem _ hx hy)

theorem lifts (l : List S) (f : M →ₗ[S] N) (hf : Function.Surjective f)
    {x : N} (h : x ∈ part l N) : ∃ y ∈ part l M, f y = x := by
  exact Submodule.smul_induction_on (p:=fun x => ∃ y ∈ part l M, f y = x) h
    (fun a ha z _ => by
      obtain ⟨y,rfl⟩ := hf z
      exact ⟨a • y,Submodule.smul_mem_smul ha Submodule.mem_top,map_smul f _ _⟩)
    (fun x y hx hy => by
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨u+v,Submodule.add_mem _ hu hv,map_add f _ _⟩)

theorem scalar (l : List S) : part l S = ideal l := by
  apply le_antisymm
  · intro x h
    exact Submodule.smul_induction_on (p:=fun x => x ∈ ideal l) h
      (fun a ha z _ => (ideal l).mul_mem_right z ha) (fun _ _ => (ideal l).add_mem)
  · intro x h
    have e : x • (1:S) ∈ part l S := Submodule.smul_mem_smul h Submodule.mem_top
    rwa [smul_eq_mul,mul_one] at e

#print axioms cons
#print axioms lifts
#print axioms scalar
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

