import HigherReconstruction.PeifferOrdinaryNormal

/-! # Normalized Hochschild cohomology with an auxiliary central scalar action -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable [SMulCommClass C k M]

def space (k C A M : Type*) [Field k] [CommRing C] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module C M] [SMulCommClass C k M]
    (n : ℤ) : Submodule C (List A → M) where
  carrier := {f | Normal k f ∧ Pure n f}
  zero_mem' := ⟨by constructor <;> intros <;> simp, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,pf⟩ ⟨hg,pg⟩
    refine ⟨?_,fun w e => by simp only [Pi.add_apply,pf w e,pg w e,add_zero]⟩
    constructor <;> intros <;> simp only [Pi.add_apply,hf.add,hg.add,hf.smul,hg.smul,
      hf.one,hg.one,smul_add,add_zero]
    abel
  smul_mem' := by
    rintro c f ⟨hf,pf⟩
    refine ⟨?_,fun w e => by simp only [Pi.smul_apply,pf w e,smul_zero]⟩
    constructor <;> intros <;> simp only [Pi.smul_apply,hf.add,hf.smul,hf.one,
      smul_add,smul_zero]
    exact smul_comm _ _ _

variable (a : Actions k C A M) (n : ℤ)

theorem preserves {f : List A → M} (h : f ∈ space k C A M n) :
    d a f ∈ space k C A M (n+1) :=
  ⟨delta_normal a h.1,delta_pure a h.2⟩

def cycles : Submodule C (List A → M) := space k C A M n ⊓ LinearMap.ker (d a)

def bounds : Submodule C (cycles a n) :=
  ((space k C A M (n-1)).map (d a)).comap (cycles a n).subtype

theorem bound_cycle {f : List A → M} (h : f ∈ space k C A M (n-1)) :
    d a f ∈ cycles a n :=
  ⟨by simpa only [sub_add_cancel] using preserves a (n-1) h,square a f⟩

abbrev HH := cycles a n ⧸ bounds a n

def classOf : cycles a n →ₗ[C] HH a n := (bounds a n).mkQ

theorem zero_iff (x : cycles a n) :
    classOf a n x = 0 ↔ ∃ f, f ∈ space k C A M (n-1) ∧ d a f = x.val :=
  Submodule.Quotient.mk_eq_zero _

#print axioms preserves
#print axioms bound_cycle
#print axioms zero_iff
end Ordinary
end HigherReconstruction.FixedPhi

