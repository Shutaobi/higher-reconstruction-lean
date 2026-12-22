import HigherReconstruction.FDWeak

/-!
# Each weak-regular step is an actual short exact cut on the successive quotients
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

abbrev level (l : List S) (M : Type u) [AddCommGroup M] [Module S M] := M ⧸ part l M

def openNil (S M : Type u) [CommRing S] [AddCommGroup M] [Module S M] :
    M ≃ₗ[S] level ([] : List S) M :=
  LinearEquiv.ofBijective (part ([]:List S) M).mkQ
    ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => (nil x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hx)),Submodule.mkQ_surjective _⟩

def upper (x : S) (l : List S) (M : Type u) [AddCommGroup M] [Module S M] :
    level l M →ₗ[S] level (x::l) M :=
  (part l M).liftQ (part (x::l) M).mkQ (fun y hy => (Submodule.Quotient.mk_eq_zero _).mpr
    ((cons _ _ _).mpr ⟨y,hy,0,by rw [smul_zero,add_zero]⟩))

def cut (x : S) (l : List S) (h : Weak M (x::l)) :
    Cut x (level l M) (level (x::l) M) where
  i := LinearMap.lsmul S _ x
  p := upper x l M
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨y,rfl⟩ := (part l M).mkQ_surjective y
    rw [Weak] at h
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (h.2 y ((Submodule.Quotient.mk_eq_zero _).mp hy))
  onto := by
    intro z
    obtain ⟨y,rfl⟩ := (part (x::l) M).mkQ_surjective z
    exact ⟨(part l M).mkQ y,rfl⟩
  exactness := by
    intro y
    obtain ⟨y,rfl⟩ := (part l M).mkQ_surjective y
    change (part (x::l) M).mkQ y = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,cons]
    constructor
    · rintro ⟨z,hz,t,rfl⟩
      refine ⟨(part l M).mkQ t,?_⟩
      have ht : (part l M).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
      rw [map_add,ht,zero_add,map_smul]
      rfl
    · rintro ⟨t,ht⟩
      obtain ⟨z,rfl⟩ := (part l M).mkQ_surjective t
      have he : y - x • z ∈ part l M := (Submodule.Quotient.eq _).mp ht.symm
      exact ⟨_,he,z,sub_add_cancel _ _⟩
  mul := fun _ => rfl

#print axioms openNil
#print axioms cut
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

