import HigherReconstruction.FCDrop

/-!
# Regularity of modules ascends along the ambient scalar quotient
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


namespace Depth
open IsLocalRing

theorem part_map (l : List S) (y : M) :
    y ∈ part l M ↔ y ∈ part (l.map (algebraMap S R)) M := by
  induction l generalizing y with
  | nil => rw [List.map_nil,nil,nil]
  | cons x l ih =>
    rw [List.map_cons,cons,cons]
    simp only [IsScalarTower.algebraMap_smul,ih]

theorem weak_map (l : List S) :
    Weak M (l.map (algebraMap S R)) → Weak M l := by
  induction l with
  | nil => exact fun _ => trivial
  | cons x l ih =>
    rw [List.map_cons,Weak,Weak]
    intro h
    refine ⟨ih h.1,fun y hy => (part_map (R:=R) l y).mpr (h.2 y ?_)⟩
    rw [IsScalarTower.algebraMap_smul]
    exact (part_map (R:=R) l _).mp hy

theorem regular_map (l : List S) (r : Regular M (l.map (algebraMap S R))) :
    Regular M l := by
  obtain ⟨a,y,hy⟩ := r
  exact ⟨weak_map l a,y,fun hn => hy ((part_map (R:=R) l _).mp hn)⟩

variable [IsLocalRing S] [IsLocalRing R]

/-- Depth at least d, in the regular-sequence definition. For dim R=d this is MCM. -/
def AtLeast (R M : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  ∃ l : List R, l.length = d ∧ (∀ x ∈ l, x ∈ maximalIdeal R) ∧ Regular M l

variable (h : Hyp S R)

include h in
theorem lift_depth {d : ℕ} (r : AtLeast R M d) : AtLeast S M d := by
  obtain ⟨l,hl,hm,hr⟩ := r
  choose f hf using h.onto
  have e : (l.map f).map (algebraMap S R) = l := by
    rw [List.map_map,show algebraMap S R ∘ f = id from funext hf,List.map_id]
  refine ⟨l.map f,by rwa [List.length_map],?_,regular_map (R:=R) _ (by rw [e];exact hr)⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  change ¬ IsUnit (f x)
  exact fun hu => (show ¬ IsUnit x from hm _ hx) ((hf x) ▸ hu.map (algebraMap S R))

omit [IsLocalRing S] [IsLocalRing R] in
include h in
theorem finite [Module.Finite R M] : Module.Finite S M := by
  letI : Module.Finite S R := Module.Finite.of_surjective (Algebra.linearMap S R) h.onto
  exact Module.Finite.trans R M

#print axioms regular_map
#print axioms lift_depth
#print axioms finite
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

