import HigherReconstruction.JTTests

/-!
# Lift the ordinary tests to every coherent array

Matching at a sufficiently high jet forces any prescribed finite group
of evaluations; no scalar limits or countable-basis choices enter.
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


structure Display (cut : ∀ n, A →ₗ[k] J n) (D : View A P J) : Prop where
  reduce : ∀ n a, D.out n (D.put a) = cut n a
  add : ∀ n x y, D.out n (x+y) = D.out n x + D.out n y
  scale : ∀ n (r : k) x, D.out n (r • x) = r • D.out n x

namespace Display
variable (d : Display cut D) (h : Tests cut f)
include d

theorem sample (n : ℕ) (x : P) : cut n (D.choose n (D.out n x)) = D.out n x :=
  (d.reduce _ _).symm.trans (D.choose_spec _ _)

theorem earlier {i j : ℕ} (hij : i ≤ j) {x : P} {a : A}
    (e : cut j a = D.out j x) : cut i a = D.out i x := by
  induction hij with
  | refl => exact e
  | @step j _ ih =>
    apply ih
    rw [← D.natural j x,← e,← d.reduce,← d.reduce,D.natural]

omit d in
def value (D : View A P J) (h : Tests cut f) (x : P) (v : V) : k :=
  let n := Classical.choose (h.read v)
  f (D.choose n (D.out n x)) v

theorem value_at (x : P) (v : V) (n : ℕ) (hn : ∀ a b, cut n a = cut n b → f a v=f b v)
    (a : A) (ha : cut n a = D.out n x) : value D h x v = f a v := by
  let i := Classical.choose (h.read v)
  let b := D.choose (max i n) (D.out (max i n) x)
  have hb : cut (max i n) b = D.out (max i n) x := d.sample _ _
  refine Eq.trans (b:=f b v) ?_ (hn _ _ ((d.earlier (le_max_right _ _) hb).trans ha.symm))
  exact Classical.choose_spec (h.read v) _ _
    ((d.sample i x).trans (d.earlier (le_max_left _ _) hb).symm)

theorem agree (x : P) (t : Finset V) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∀ a, cut m a=D.out m x → ∀ v ∈ t, value D h x v=f a v := by
  obtain ⟨n,hn⟩ := h.reads t
  exact ⟨n,fun _ hnm a ha v hv =>
    d.value_at h x v n (fun p q hq => hn p q hq v hv) a (d.earlier hnm ha)⟩

theorem approximant (x : P) (t : Finset V) (i : ℕ) :
    ∃ a : A, cut i a = D.out i x ∧ ∀ v ∈ t, value D h x v = f a v := by
  obtain ⟨n,hn⟩ := d.agree h x t
  exact ⟨_,d.earlier (le_max_left i n) (d.sample _ x),
    hn _ (le_max_right i n) _ (d.sample _ x)⟩

def lift : P →ₗ[k] Dual k V where
  toFun x := {
    toFun := value D h x
    map_add' := by
      intro v w
      obtain ⟨a,_,ha⟩ := d.approximant h x {v,w,v+w} 0
      rw [ha _ (by simp),ha v (by simp),ha w (by simp),map_add]
    map_smul' := by
      intro r v
      obtain ⟨a,_,ha⟩ := d.approximant h x {v,r•v} 0
      rw [ha _ (by simp),ha v (by simp),map_smul]
      rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext;intro v
    obtain ⟨n,hn⟩ := h.read v
    have hx := d.sample n x
    have hy := d.sample n y
    change value D h (x+y) v=value D h x v + value D h y v
    rw [d.value_at h x v n hn _ hx,d.value_at h y v n hn _ hy,
      d.value_at h (x+y) v n hn (D.choose n (D.out n x) + D.choose n (D.out n y))
        (by rw [map_add,hx,hy,d.add]),map_add,LinearMap.add_apply]
  map_smul' := by
    intro r x
    apply LinearMap.ext;intro v
    obtain ⟨n,hn⟩ := h.read v
    have hx := d.sample n x
    change value D h (r•x) v = r • value D h x v
    rw [d.value_at h x v n hn _ hx,
      d.value_at h (r•x) v n hn (r • D.choose n (D.out n x))
        (by rw [map_smul,hx,d.scale]),map_smul,LinearMap.smul_apply]

theorem lift_put (a : A) : d.lift h (D.put a) = f a := by
  apply LinearMap.ext;intro v
  obtain ⟨n,hn⟩ := h.read v
  exact d.value_at h _ _ n hn a (d.reduce _ _).symm

#print axioms lift_put
#print axioms approximant
end Display
end Joint
end HigherReconstruction.PCDual
