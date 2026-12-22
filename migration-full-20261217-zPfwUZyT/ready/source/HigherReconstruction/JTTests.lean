import HigherReconstruction.PDPure
import HigherReconstruction.PCBinLimit

/-!
# A common presentation of simultaneous jets and weak-dual coordinates

The dense source A need not already be complete. One can read every
finite set of tests at some jet level, and conversely, finitely many
tests determine each entire jet. Both approximation clauses refer to
the original algebraic vectors.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint

variable {A B C P : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P]
  {J L : ℕ → Type u} [∀ i, AddCommGroup (J i)] [∀ i, Module k (J i)]
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  {cut : ∀ n, A →ₗ[k] J n} {cut' : ∀ n, B →ₗ[k] L n}
  {ι κ : Type u}


/-- Surjective finite reductions with the topology of the given test family. -/
structure Tests (cut : ∀ n, A →ₗ[k] J n) (f : A →ₗ[k] Dual k V) : Prop where
  onto : ∀ n, Function.Surjective (cut n)
  lower : ∀ i j, i ≤ j → ∀ a b, cut j a = cut j b → cut i a = cut i b
  dense : ∀ l : Dual k V, ∀ t : Finset V, ∃ a, ∀ v ∈ t, f a v = l v
  read : ∀ v : V, ∃ n : ℕ, ∀ a b, cut n a = cut n b → f a v = f b v
  see : ∀ n : ℕ, ∃ t : Finset V, ∀ a b, (∀ v ∈ t, f a v = f b v) → cut n a = cut n b

theorem through (p : A →ₗ[k] B) (q : A →ₗ[k] C) (hp : Function.Surjective p)
    (h : ∀ x y, p x = p y → q x = q y) : ∃ g : B →ₗ[k] C, g.comp p = q := by
  obtain ⟨u,hu⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨q.comp u, LinearMap.ext (fun x => h _ _ ?_)⟩
  exact LinearMap.congr_fun hu (p x)

namespace Tests
variable {f : A →ₗ[k] Dual k V} (h : Tests cut f)

include h in
theorem reads (t : Finset V) :
    ∃ n : ℕ, ∀ a b, cut n a = cut n b → ∀ v ∈ t, f a v = f b v := by
  choose N hN using h.read
  exact ⟨t.sup N,fun a b hab v hv =>
    hN v _ _ (h.lower _ _ (Finset.le_sup hv) a b hab)⟩

def lookup (f : A →ₗ[k] Dual k V) (b : Module.Basis ι k V) (s : Finset ι) :
    A →ₗ[k] (s → k) := (Rect.cut b s).comp f

variable (b : Module.Basis ι k V)
include h

theorem lookup_onto (s : Finset ι) : Function.Surjective (lookup f b s) := by
  intro l
  obtain ⟨m,rfl⟩ := Rect.cut_onto b s l
  obtain ⟨a,ha⟩ := h.dense m (s.image b)
  exact ⟨a,funext (fun i => ha _ (Finset.mem_image_of_mem b i.property))⟩

theorem via_lookup (n : ℕ) :
    ∃ (s : Finset ι) (u : (s → k) →ₗ[k] J n), u.comp (lookup f b s) = cut n := by
  obtain ⟨t,ht⟩ := h.see n
  obtain ⟨s,hs⟩ := Rect.finitely_controlled b t
  exact ⟨s,through _ _ (h.lookup_onto b s) (fun a a' he => ht a a' (hs _ _ he))⟩

theorem via_cut (s : Finset ι) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ u : J m →ₗ[k] (s → k), u.comp (cut m) = lookup f b s := by
  obtain ⟨n,hn⟩ := h.reads (s.image b)
  refine ⟨n,fun m hnm => through _ _ (h.onto m) ?_⟩
  intro x y he
  funext i
  exact hn x y (h.lower _ _ hnm x y he) _ (Finset.mem_image_of_mem b i.property)

#print axioms via_cut
#print axioms via_lookup
end Tests
end Joint
end HigherReconstruction.PCDual
