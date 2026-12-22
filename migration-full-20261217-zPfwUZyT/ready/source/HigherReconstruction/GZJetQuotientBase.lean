
import HigherReconstruction.GZSandwichBridge
noncomputable section
namespace HigherReconstruction.PCDual.GZ.JetQuotient
open PCTensor Topology
open scoped Classical
universe u
variable {k S : Type u} [Field k] (length : S → ℕ)

abbrev Short (n : ℕ) := {s : S // length s ≤ n}
abbrev Jet (k : Type u) [Field k] (n : ℕ) := Short length n → k

def cut (n : ℕ) : (S → k) →ₗ[k] Jet length k n :=
  LinearMap.pi fun s => LinearMap.proj s.val

def down {m n : ℕ} (h : m ≤ n) : Jet length k n →ₗ[k] Jet length k m :=
  LinearMap.pi fun s => LinearMap.proj ⟨s.val,s.property.trans h⟩

@[simp] theorem down_cut {m n : ℕ} (h : m ≤ n) (x : S → k) :
    down length h (cut length n x) = cut length m x := rfl

def extend (n : ℕ) (x : Jet length k n) : S → k :=
  fun s => if h : length s ≤ n then x ⟨s,h⟩ else 0

@[simp] theorem cut_extend (n : ℕ) (x : Jet length k n) :
    cut length n (extend length n x) = x := by
  funext s
  exact dif_pos s.property

variable (L : Submodule k (S → k))

abbrev Stage (n : ℕ) := Jet length k n ⧸ L.map (cut length n)

def stageMap {m n : ℕ} (h : m ≤ n) : Stage length L n →ₗ[k] Stage length L m :=
  (L.map (cut length n)).mapQ (L.map (cut length m)) (down length h) (by
    rintro z ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩)

def finiteClass (n : ℕ) : (S → k) →ₗ[k] Stage length L n :=
  (L.map (cut length n)).mkQ.comp (cut length n)

def read (n : ℕ) : ((S → k) ⧸ L) →ₗ[k] Stage length L n :=
  L.liftQ (finiteClass length L n) (by
    intro x hx
    exact LinearMap.mem_ker.mpr
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x,hx,rfl⟩))

@[simp] theorem read_mk (n : ℕ) (x : S → k) :
    read length L n (L.mkQ x) = finiteClass length L n x := rfl

@[simp] theorem stageMap_class {m n : ℕ} (h : m ≤ n) (x : Jet length k n) :
    stageMap length L h ((L.map (cut length n)).mkQ x) =
      (L.map (cut length m)).mkQ (down length h x) := rfl

def tower : Submodule k (∀ n, Stage length L n) where
  carrier := {x | ∀ n, stageMap length L (Nat.le_succ n) (x (n+1)) = x n}
  zero_mem' n := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply,Pi.add_apply,map_add,hx n,hy n]
  smul_mem' a x hx n := by rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx n]

abbrev Limit := ↥(tower length L)

def compare : ((S → k) ⧸ L) →ₗ[k] Limit length L :=
  (LinearMap.pi (read length L)).codRestrict (tower length L) (by
    intro x
    obtain ⟨f,rfl⟩ := L.mkQ_surjective x
    intro n
    rfl)

@[simp] theorem compare_read (x : (S → k) ⧸ L) (n : ℕ) :
    (compare length L x).val n = read length L n x := rfl

#print axioms compare
end HigherReconstruction.PCDual.GZ.JetQuotient

