import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Constructions

/-!
# The completed tensor over a ring: all open pairs

For two modules with countable linear neighbourhood bases, the completed
tensor is the compatible-family submodule over ALL pairs of open submodules.
Both the reduction and the tensor at a finite stage are ordinary R-linear
operations. No assertion of separatedness or completeness of either factor
enters this definition.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open scoped TensorProduct
universe u v w
variable {R : Type u} [CommRing R]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {M : Type w} [AddCommGroup M] [Module R M]

structure Basis (R : Type u) [CommRing R] (P : Type v) [AddCommGroup P] [Module R P] where
  atLevel : ℕ → Submodule R P
  anti : Antitone atLevel

namespace Basis
variable (F : Basis R P)

def topology : TopologicalSpace P where
  IsOpen s := ∀ x ∈ s, ∃ n, ∀ y, y - x ∈ F.atLevel n → y ∈ s
  isOpen_univ x _ := ⟨0,fun _ _ => trivial⟩
  isOpen_inter s t hs ht x hx := by
    obtain ⟨a,ha⟩ := hs x hx.1
    obtain ⟨b,hb⟩ := ht x hx.2
    exact ⟨max a b,fun y hy =>
      ⟨ha y (F.anti (le_max_left a b) hy),hb y (F.anti (le_max_right a b) hy)⟩⟩
  isOpen_sUnion s hs x hx := by
    obtain ⟨t,ht,hxt⟩ := hx
    obtain ⟨n,hn⟩ := hs t ht x hxt
    exact ⟨n,fun y hy => ⟨t,ht,hn y hy⟩⟩

def Open (U : Submodule R P) : Prop := ∃ n, F.atLevel n ≤ U

theorem open_iff (U : Submodule R P) :
    @IsOpen P F.topology (U : Set P) ↔ F.Open U := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h 0 U.zero_mem
    exact ⟨n,fun y hy => hn y (by simpa using hy)⟩
  · rintro ⟨n,hn⟩ x hx
    refine ⟨n,fun y hy => ?_⟩
    exact (U.sub_mem_iff_left hx).mp (hn hy)

abbrev Opens := {U : Submodule R P // F.Open U}
def stage (n : ℕ) : F.Opens := ⟨F.atLevel n,n,le_rfl⟩

end Basis

variable (F : Basis R P) (G : Basis R M)
abbrev Pair := F.Opens × G.Opens

def diag (n : ℕ) : Pair F G := (F.stage n,G.stage n)
theorem diag_antitone : Antitone (diag F G) := fun _ _ h => ⟨F.anti h,G.anti h⟩

theorem cofinal (a : Pair F G) : ∃ n, diag F G n ≤ a := by
  obtain ⟨r,hr⟩ := a.1.property
  obtain ⟨s,hs⟩ := a.2.property
  exact ⟨max r s, (F.anti (le_max_left r s)).trans hr,(G.anti (le_max_right r s)).trans hs⟩

variable {F G}
abbrev Jet (a : Pair F G) := (P ⧸ a.1.val) ⊗[R] (M ⧸ a.2.val)

def proj (a : Pair F G) : P ⊗[R] M →ₗ[R] Jet a :=
  TensorProduct.map a.1.val.mkQ a.2.val.mkQ

theorem proj_surj (a : Pair F G) : Function.Surjective (proj a) :=
  TensorProduct.map_surjective a.1.val.mkQ_surjective a.2.val.mkQ_surjective

def down {a b : Pair F G} (h : a ≤ b) : Jet a →ₗ[R] Jet b :=
  TensorProduct.map (Submodule.factor (show a.1.val ≤ b.1.val from h.1))
                    (Submodule.factor (show a.2.val ≤ b.2.val from h.2))

@[simp] theorem down_proj {a b : Pair F G} (h : a ≤ b) (x : P ⊗[R] M) :
    down h (proj a x) = proj b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add]

variable (F G)
def compatible : Submodule R ((a : Pair F G) → Jet a) where
  carrier := {x | ∀ a b (h : a ≤ b), down h (x a) = x b}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {_ _} hx hy a b h =>
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hx a b h) (hy a b h))
  smul_mem' := fun c _ hx a b h =>
    (map_smul _ _ _).trans (congrArg (c • ·) (hx a b h))

abbrev Completed := ↥(compatible F G)
def canonical : P ⊗[R] M →ₗ[R] Completed F G where
  toFun x := ⟨fun a => proj a x,fun _ _ h => down_proj h x⟩
  map_add' x y := Subtype.ext (funext fun a => map_add (proj a) x y)
  map_smul' c x := Subtype.ext (funext fun a => map_smul (proj a) c x)

theorem canonical_at (x : P ⊗[R] M) (a : Pair F G) : (canonical F G x).val a = proj a x := rfl

theorem pair_lift (z : Completed F G) (a b : Pair F G) :
    ∃ x : P ⊗[R] M, proj a x = z.val a ∧ proj b x = z.val b := by
  obtain ⟨i,hi⟩ := cofinal F G a
  obtain ⟨j,hj⟩ := cofinal F G b
  have ha := (diag_antitone F G (le_max_left i j)).trans hi
  have hb := (diag_antitone F G (le_max_right i j)).trans hj
  obtain ⟨x,hx⟩ := proj_surj _ (z.val (diag F G (max i j)))
  exact ⟨x,(down_proj ha x).symm.trans ((congrArg (down ha) hx).trans (z.property _ _ ha)),
    (down_proj hb x).symm.trans ((congrArg (down hb) hx).trans (z.property _ _ hb))⟩

theorem ext_diag {x y : Completed F G}
    (he : ∀ n, x.val (diag F G n) = y.val (diag F G n)) : x = y := by
  apply Subtype.ext
  funext a
  obtain ⟨n,hn⟩ := cofinal F G a
  exact (x.property _ _ hn).symm.trans
    ((congrArg (down hn) (he n)).trans (y.property _ _ hn))

#print axioms Basis.open_iff
#print axioms cofinal
#print axioms pair_lift
#print axioms ext_diag
end HigherReconstruction.PCTensor

