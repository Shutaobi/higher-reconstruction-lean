import HigherReconstruction.JTLift

/-!
# Every weak coefficient functional corresponds to one coherent array

Injectivity by finite jet control and surjectivity by constructing a
compatible family. In particular there is no assumption that the
ordinary-to-completed map is onto.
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

variable {f : A →ₗ[k] Dual k V} {D : View A P J}

namespace Display
variable (d : Display cut D) (h : Tests cut f)

theorem controls (n : ℕ) :
    ∃ t : Finset V, ∀ x y, (∀ v ∈ t, d.lift h x v = d.lift h y v) → D.out n x=D.out n y := by
  obtain ⟨t,ht⟩ := h.see n
  refine ⟨t,?_⟩
  intro x y e
  obtain ⟨a,hax,ha⟩ := d.approximant h x t n
  obtain ⟨b,hby,hb⟩ := d.approximant h y t n
  rw [← hax,← hby]
  exact ht a b (fun v hv => (ha v hv).symm.trans ((e v hv).trans (hb v hv)))

theorem injective : Function.Injective (d.lift h) := by
  intro x y e
  apply D.ext;intro n
  obtain ⟨t,ht⟩ := d.controls h n
  exact ht x y (fun v _ => LinearMap.congr_fun e v)

theorem onto : Function.Surjective (d.lift h) := by
  intro l
  choose t ht using h.see
  choose a ha using fun n => h.dense l (t n)
  have hb (i j : ℕ) (hij : i ≤ j) (b : A) (eb : ∀ v ∈ t j, f b v = l v) :
      cut i b = cut i (a j) :=
    h.lower i j hij b (a j) (ht j _ _ (fun v hv => (eb v hv).trans (ha j v hv).symm))
  have nat (n : ℕ) : D.step n (cut (n+1) (a (n+1))) = cut n (a n) := by
    obtain ⟨b,hb'⟩ := h.dense l (t n ∪ t (n+1))
    rw [← d.reduce,D.natural,d.reduce,
      ← hb n (n+1) n.le_succ b (fun v hv => hb' v (Finset.mem_union_right _ hv))]
    exact hb n n le_rfl b (fun v hv => hb' v (Finset.mem_union_left _ hv))
  obtain ⟨x,hx⟩ := D.full (fun n => cut n (a n)) nat
  refine ⟨x,LinearMap.ext ?_⟩
  intro v
  obtain ⟨n,hn⟩ := h.read v
  obtain ⟨b,he⟩ := h.dense l (insert v (t n))
  have he' : cut n b = D.out n x :=
    (hb n n le_rfl b (fun w hw => he w (Finset.mem_insert_of_mem hw))).trans (hx n).symm
  exact (d.value_at h x v n hn b he').trans (he _ (Finset.mem_insert_self _ _))

def iso : P ≃ₗ[k] Dual k V := LinearEquiv.ofBijective (d.lift h) ⟨d.injective h,d.onto h⟩

theorem iso_put (a : A) : d.iso h (D.put a) = f a := d.lift_put h a

#print axioms iso
#print axioms iso_put
end Display
end Joint
end HigherReconstruction.PCDual
