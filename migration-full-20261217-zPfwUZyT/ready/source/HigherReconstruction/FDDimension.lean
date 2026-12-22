import Mathlib.Data.List.Induction
import HigherReconstruction.FDFree
import HigherReconstruction.FDInject
import HigherReconstruction.FDStrict

/-!
# A regular system of parameters bounds every finite free resolution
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
variable [IsLocalRing S] [IsNoetherianRing S] [Module.Finite S M]

theorem maximal (l : List S) (gen : ideal l = maximalIdeal S) (reg : Weak M l) :
    Module.Free S M := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' S M
  let e := cover p hp
  apply e.free
  apply residue_ext e
  intro y hy
  have eq := strict e l reg y
  rw [part,part,gen] at eq
  exact eq hy

omit [IsLocalRing S] [IsNoetherianRing S] [Module.Finite S M] in
theorem suffix (t l : List S) (h : Weak M (t ++ l)) : Weak M l := by
  induction t with
  | nil => exact h
  | cons x t ih => rw [List.cons_append,Weak] at h;exact ih h.1

theorem push (t l : List S) (gen : ideal (t ++ l) = maximalIdeal S)
    (a : Weak S (t ++ l)) (reg : Weak M l) : Bound S t.length M := by
  induction t using List.reverseRecOn generalizing M l with
  | nil =>
    rw [List.length_nil,Bound]
    exact maximal l gen reg
  | append_singleton t x ih =>
    rw [List.length_append,List.length_singleton,Bound]
    intro N F _ _ _ _ _ _ _ e
    rw [List.append_assoc,List.singleton_append] at a gen
    exact ih (x::l) gen a (step e x l reg (free _ (suffix t _ a)))

theorem dimension (l : List S) (gen : ideal l = maximalIdeal S)
    (a : Weak S l) : Bound S l.length M := by
  exact push (M:=M) l [] (by rwa [List.append_nil]) (by rwa [List.append_nil]) trivial

#print axioms maximal
#print axioms push
#print axioms dimension
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

