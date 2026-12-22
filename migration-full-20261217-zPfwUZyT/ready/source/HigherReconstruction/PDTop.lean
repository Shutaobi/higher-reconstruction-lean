import HigherReconstruction.PDTotal

/-!
# h-filtration quotients and the actual induced maps

A layer class is a boundary iff its leading word is an internal
boundary. No splitting of the total complex as complexes is used.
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

namespace Faces
variable (a : Faces P)

theorem boundary_iff (q : ℕ) (n : ℤ) (x : (a.layer q).Z n) :
    (Submodule.Quotient.mk x : (a.layer q).H n) = 0 ↔
      ∃ y ∈ (P.term q).C (n-1), x.val q = (P.term q).d y := by
  rw [Window.zero_iff]
  constructor
  · rintro ⟨y,hy,hi,he⟩
    refine ⟨y q, hy q,?_⟩
    have hz : x.val q - a.total.d y q = 0 := he q (le_refl _)
    rw [a.top_d q hi] at hz
    exact sub_eq_zero.mp hz
  · rintro ⟨y,hy,he⟩
    refine ⟨Pi.single q y,single_grade q hy,single_stage q y,?_⟩
    have h : x.val - a.total.d (Pi.single q y) ∈ P.stage (q+1) :=
      (P.stage _).sub_mem x.property.2.1 (a.stable _ (single_stage q y))
    apply (lower_iff _ h).mpr
    rw [Pi.sub_apply,a.top_d q (single_stage q y),Pi.single_eq_same,he,sub_self]
end Faces

namespace Map
variable (f : Map P Q)

def apply : Q.Total →ₗ[k] P.Total :=
  LinearMap.pi (fun i => (f.word i).pc.f.comp (LinearMap.proj i))

theorem apply_word (x : Q.Total) (q : ℕ) : f.apply x q = (f.word q).pc.f (x q) := rfl

def Natural (a : Faces P) (b : Faces Q) : Prop :=
  ∀ q x, (f.word q).pc.f (b.δ q x) = a.δ q ((f.word (q+1)).pc.f x)

variable {f} {a : Faces P} {b : Faces Q}

def chain (h : f.Natural a b) : Chain b.total a.total where
  f := f.apply
  graded := by intro n x hx q; exact (f.word q).pc.graded (hx q)
  comm := by
    intro x;funext i
    change f.apply (b.d x) i = a.d (f.apply x) i
    rw [apply_word,Faces.d_apply,Faces.d_apply,map_add,apply_word,apply_word,h i]
    exact congrArg (· + _) ((f.word i).pc.comm _)

def filtered (h : f.Natural a b) : Filtered (chain h) b.filtration a.filtration where
  stable i := by
    intro x hx j hj
    change f.apply x j = 0
    rw [apply_word,hx j hj,map_zero]

def gr (h : f.Natural a b) (i : ℕ) : Compatible (chain h) (b.layer i) (a.layer i) :=
  (filtered h).layer i

theorem gr_word (h : f.Natural a b) (i : ℕ) (n : ℤ) (x : (b.layer i).Z n) :
    ((gr h i).cycles n x).val i = (f.word i).pc.f (x.val i) := rfl

#print axioms Faces.boundary_iff
#print axioms gr_word
end Map
end Pieces
end HigherReconstruction.PCDual

