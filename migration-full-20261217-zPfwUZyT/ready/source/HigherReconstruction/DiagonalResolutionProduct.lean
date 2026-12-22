import HigherReconstruction.DiagonalEnrichedBoundaries

/-!
# Multiplication on representatives in the K-injective endomorphism model

A degree-n endomorphism of J represents f if it intertwines η with f up
to a boundary. Such lifts exist, are unique up to boundaries, and their
ordinary composition represents the composite. This does not put a
spurious product on the mapping complex Hom(M,J).
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q}
variable (R : Resolution M) {n m t : ℤ}

abbrev out := before R.unit R.J
theorem out_quasi : Quasi (out R) := R.localizes M R.J R.unit R.iso

def Represents (f : (maps M M).X n) (F : (maps R.J R.J).X n) : Prop :=
  (maps M M).d n f = 0 ∧ (maps R.J R.J).d n F = 0 ∧
    times (zero_add n) (closedMap R.unit) f - (out R).app n F ∈ boundaries (maps M R.J) n

theorem lift_exists (f : (maps M M).X n) (h : (maps M M).d n f = 0) :
    ∃ F, Represents R f F := by
  obtain ⟨F,hF,e⟩ := boundary_lift (out R) (out_quasi R)
    (times (zero_add n) (closedMap R.unit) f) (times_closed _ (closed_d _) h)
  exact ⟨F,h,hF,e⟩

theorem lift_unique {f : (maps M M).X n} {F G : (maps R.J R.J).X n}
    (h : Represents R f F) (k : Represents R f G) :
    F-G ∈ boundaries (maps R.J R.J) n := by
  apply boundary_detect (out R) (out_quasi R)
  · rw [map_sub,h.2.1,k.2.1,sub_zero]
  · have e := (boundaries (maps M R.J) n).sub_mem k.2.2 h.2.2
    rw [map_sub]
    convert e using 1
    abel

theorem lift_one : Represents R (one M) (one R.J) := by
  refine ⟨closed_d _,closed_d _,?_⟩
  change times _ _ _ - (before R.unit R.J).app 0 _ ∈ _
  rw [before_eq,times_one,one_times,sub_self]
  exact Submodule.zero_mem _

theorem lift_times (e : n+m=t) {f : (maps M M).X n} {g : (maps M M).X m}
    {F : (maps R.J R.J).X n} {G : (maps R.J R.J).X m}
    (h : Represents R f F) (k : Represents R g G) :
    Represents R (times e f g) (times e F G) := by
  refine ⟨times_closed e h.1 k.1,times_closed e h.2.1 k.2.1,?_⟩
  have s := (boundaries (maps M R.J) t).add_mem
    (boundary_times e h.2.2 k.1) (times_boundary e h.2.1 k.2.2)
  unfold out at s ⊢
  rw [sub_times,times_sub,before_eq,before_eq,
    times_assoc (zero_add n) e e (zero_add t),times_assoc (add_zero n) e (zero_add m) e,
    ← times_assoc e (add_zero t) (add_zero m) e] at s
  rw [before_eq]
  convert s using 1
  abel

#print axioms out_quasi
#print axioms lift_exists
#print axioms lift_unique
#print axioms lift_one
#print axioms lift_times
end
end HigherReconstruction.DiagonalEnriched
