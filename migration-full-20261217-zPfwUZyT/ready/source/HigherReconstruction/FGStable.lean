import HigherReconstruction.FGSplit

/-!
# Homological bounds descend along summands and are unchanged by adding a free module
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


variable [IsNoetherianRing S] [IsLocalRing S] [Module.Finite S M] [Module.Finite S N]

theorem bound_factor {n : ℕ} (h : Bound S n (M × N)) :
    Bound S n M := by
  induction n generalizing M N with
  | zero =>
    rw [Bound] at h ⊢
    letI := h
    letI := Module.Projective.of_split (LinearMap.inl S M N) (LinearMap.fst S M N) rfl
    exact free_projective
  | succ n ih =>
    rw [Bound]
    intro K F _ _ _ _ _ _ _ e
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' S N
    exact ih (bound_step h (e.product (cover p hp)))

omit [Module.Finite S M] [Module.Finite S N] in
theorem bound_add [Module.Free S N] {n : ℕ} (h : Bound S n M) : Bound S n (M × N) := by
  cases n with
  | zero =>
    rw [Bound] at h ⊢
    letI := h
    infer_instance
  | succ n =>
    rw [Bound]
    intro K F _ _ _ _ _ _ _ e
    obtain ⟨b,hb⟩ := e.snd.retract_proj
    letI := Module.Projective.of_split e.snd.i b (LinearMap.ext hb)
    letI : Module.Free S (LinearMap.ker ((LinearMap.snd S M N).comp e.p)) := free_projective
    exact bound_step h e.fst

theorem bound_summand {n : ℕ} (h : Bound S n M)
    (i : N →ₗ[S] M) (p : M →ₗ[S] N) (eq : p.comp i = LinearMap.id) : Bound S n N := by
  let j := (LinearMap.ker p).subtype
  let f := i.coprod j
  have e (x : N × LinearMap.ker p) : p (f x) = x.1 := by
    change p (i x.1 + x.2.val) = x.1
    rw [map_add,show p (i x.1) = x.1 from LinearMap.congr_fun eq x.1,
      show p x.2.val = 0 from x.2.property,add_zero]
  have hi : Function.Injective f := by
    intro x y he
    have hs : x.1 = y.1 := (e _).symm.trans ((congrArg p he).trans (e _))
    change i x.1 + x.2.val = i y.1 + y.2.val at he
    rw [hs] at he
    exact Prod.ext hs (Subtype.ext (add_left_cancel he))
  have ho : Function.Surjective f := by
    intro x
    have z : x - i (p x) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker,map_sub,show p (i (p x)) = p x from LinearMap.congr_fun eq _,sub_self]
    exact ⟨(p x,⟨_,z⟩),show i (p x) + (x - i (p x)) = x by rw [add_comm,sub_add_cancel]⟩
  exact bound_factor (Depth.bound_congr (LinearEquiv.ofBijective f ⟨hi,ho⟩) n h)

#print axioms bound_factor
#print axioms bound_add
#print axioms bound_summand
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

