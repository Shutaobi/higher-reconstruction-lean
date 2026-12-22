import HigherReconstruction.PDWords

/-!
# The actual total product of h-words and its finite-in-each-degree filtration

Only the off-diagonal map δ (replace one h by e) is supplied. The
internal map, signed tensor powers, word grading and filtration are
all fixed. Its mixed relations and square are hypotheses at this
stage, not an assumption of a total comparison or convergence.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

namespace Pieces
variable {P Q : Pieces k}

abbrev At (P : Pieces k) (q : ℕ) := (P.word q).E
abbrev Total (P : Pieces k) := ∀ q, P.At q
abbrev term (P : Pieces k) (q : ℕ) : Grading k (P.At q) := (P.word q).data.pc

def grade (P : Pieces k) (n : ℤ) : Submodule k P.Total where
  carrier := {x | ∀ i, x i ∈ (P.term i).C n}
  zero_mem' := by intro i;exact ((P.term i).C _).zero_mem
  add_mem' := by intro x y hx hy i;exact ((P.term i).C _).add_mem (hx i) (hy i)
  smul_mem' := by intro c x hx i;exact ((P.term i).C _).smul_mem _ (hx i)

def stage (P : Pieces k) (q : ℕ) : Submodule k P.Total where
  carrier := {x | ∀ i, q ≤ i → x i = 0}
  zero_mem' := by intro i _;rfl
  add_mem' := by intro x y hx hy i hi;simp only [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by intro c x hx i hi;simp only [Pi.smul_apply,hx i hi,smul_zero]

theorem exhaust (P : Pieces k) (n : ℤ) : P.grade n ≤ P.stage ((-n).toNat+1) := by
  intro x hx i hi
  exact P.stop n i hi (hx i)

theorem stage_mono (P : Pieces k) : Monotone P.stage := by
  intro i j h x hx l hl
  exact hx l (le_trans h hl)

theorem single_grade (q : ℕ) {n : ℤ} {x : P.At q} (hx : x ∈ (P.term q).C n) :
    (Pi.single q x : P.Total) ∈ P.grade n := by
  intro i
  by_cases h : i=q
  · subst i;rw [Pi.single_eq_same];exact hx
  · rw [Pi.single_eq_of_ne h];exact ((P.term i).C _).zero_mem

theorem single_stage (q : ℕ) (x : P.At q) : (Pi.single q x : P.Total) ∈ P.stage (q+1) := by
  intro i hi
  rw [Pi.single_eq_of_ne (show i ≠ q by omega)]

structure Faces (P : Pieces k) where
  δ : ∀ q, P.At (q+1) →ₗ[k] P.At q
  shift : ∀ q, ∀ {n x}, x ∈ (P.term (q+1)).C n → δ q x ∈ (P.term q).C (n+1)
  anti : ∀ q x, (P.term q).d (δ q x) + δ q ((P.term (q+1)).d x) = 0
  sq : ∀ q x, δ q (δ (q+1) x) = 0

namespace Faces
variable (a : Faces P)

def d : Module.End k P.Total :=
  LinearMap.pi (fun q => ((P.term q).d.comp (LinearMap.proj q)) +
    ((a.δ q).comp (LinearMap.proj (q+1))))

theorem d_apply (x : P.Total) (q : ℕ) :
    a.d x q = (P.term q).d (x q) + a.δ q (x (q+1)) := rfl

theorem square (x : P.Total) : a.d (a.d x) = 0 := by
  funext q
  rw [d_apply,d_apply,d_apply,map_add,map_add,(P.term q).sq,a.sq,zero_add,add_zero]
  exact a.anti _ _

def total : Grading k P.Total where
  C := P.grade
  d := a.d
  sq := a.square
  shift := by
    intro n x hx q
    exact ((P.term q).C _).add_mem ((P.term q).shift (hx q)) (a.shift q (hx (q+1)))

theorem stable (i : ℕ) {x : P.Total} (hx : x∈P.stage i) : a.d x∈P.stage i := by
  intro q hq
  rw [a.d_apply,hx q hq,hx _ (by omega),map_zero,map_zero,zero_add]

def filtration : HFiltration a.total where
  F := P.stage
  initial := by
    refine bot_unique ?_
    intro x hx
    change x = 0
    exact funext (fun q => hx q (Nat.zero_le _))
  mono := P.stage_mono
  stable := a.stable
  exhaust := P.exhaust

theorem top_d (q : ℕ) {x : P.Total} (hx : x∈P.stage (q+1)) :
    a.total.d x q = (P.term q).d (x q) := by
  change a.d x q = _
  rw [d_apply,hx _ (le_refl _),map_zero,add_zero]

theorem lower_iff (q : ℕ) {x : P.Total} (hx : x∈P.stage (q+1)) :
    x∈P.stage q ↔ x q = 0 := by
  constructor
  · exact fun h => h _ (le_refl _)
  · intro h i hi
    rcases hi.eq_or_lt with rfl|g
    · exact h
    · exact hx i g

abbrev layer (q : ℕ) := a.filtration.layer q

theorem closed {q : ℕ} {n : ℤ} (x : (a.layer q).Z n) : (P.term q).d (x.val q) = 0 :=
  (a.top_d q x.property.2.1).symm.trans (x.property.2.2 q (le_refl _))

def liftCycle {q : ℕ} {n : ℤ} (x : P.At q) (hx : x ∈ (P.term q).C n)
    (hd : (P.term q).d x = 0) : (a.layer q).Z n := by
  refine ⟨Pi.single q x, single_grade q hx, single_stage q x,?_⟩
  have hi := a.stable _ (single_stage q x)
  apply (lower_iff q hi).mpr
  rw [← show a.total.d = a.d from rfl, a.top_d q (single_stage q x), Pi.single_eq_same,hd]

#print axioms filtration
#print axioms liftCycle
end Faces
end Pieces
end HigherReconstruction.PCDual

