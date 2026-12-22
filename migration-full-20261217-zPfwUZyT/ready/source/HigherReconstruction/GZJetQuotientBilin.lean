
import HigherReconstruction.GZJetQuotientTopology
import HigherReconstruction.GJQuot
noncomputable section
namespace HigherReconstruction.PCDual.GZ.JetQuotient
open PCTensor Topology Jacobi
open scoped Classical
universe u
variable {k S : Type u} [Field k] (length : S → ℕ) (B : Bilin k (S → k))

def extension (n : ℕ) : Jet length k n →ₗ[k] (S → k) where
  toFun := extend length n
  map_add' x y := by funext s; by_cases hs : length s ≤ n <;> simp [extend,hs]
  map_smul' c x := by funext s; by_cases hs : length s ≤ n <;> simp [extend,hs]

def jetProduct (n : ℕ) : Jet length k n →ₗ[k] Jet length k n →ₗ[k] Jet length k n where
  toFun x := (cut length n).comp ((B.mul (extension length n x)).comp (extension length n))
  map_add' x y := by
    apply LinearMap.ext; intro z
    change cut length n (B.mul (extension length n (x+y)) (extension length n z)) =
      cut length n (B.mul (extension length n x) (extension length n z)) +
        cut length n (B.mul (extension length n y) (extension length n z))
    rw [map_add,map_add,LinearMap.add_apply,map_add]
  map_smul' c x := by
    apply LinearMap.ext; intro y
    change cut length n (B.mul (extension length n (c • x)) (extension length n y)) =
      c • cut length n (B.mul (extension length n x) (extension length n y))
    rw [map_smul,map_smul,LinearMap.smul_apply,map_smul]

def Compatible (n : ℕ) : Prop :=
  ∀ x y, jetProduct length B n (cut length n x) (cut length n y) = cut length n (B.mul x y)

def jetBilin (n : ℕ) (h : Compatible length B n) : Bilin k (Jet length k n) where
  one := cut length n B.one
  mul := jetProduct length B n
  left x := by
    obtain ⟨x,rfl⟩ : ∃ y, cut length n y = x := ⟨_,cut_extend length n x⟩
    rw [h,B.left]
  right x := by
    obtain ⟨x,rfl⟩ : ∃ y, cut length n y = x := ⟨_,cut_extend length n x⟩
    rw [h,B.right]
  assoc x y z := by
    obtain ⟨x,rfl⟩ : ∃ u, cut length n u = x := ⟨_,cut_extend length n x⟩
    obtain ⟨y,rfl⟩ : ∃ u, cut length n u = y := ⟨_,cut_extend length n y⟩
    obtain ⟨z,rfl⟩ : ∃ u, cut length n u = z := ⟨_,cut_extend length n z⟩
    rw [h,h,h,h,B.assoc]

variable {L : Submodule k (S → k)} (A : B.Two L)

def jetIdeal (n : ℕ) (h : Compatible length B n) :
    (jetBilin length B n h).Two (L.map (cut length n)) where
  left x z hz := by
    obtain ⟨y,hy,rfl⟩ := hz
    obtain ⟨x,rfl⟩ : ∃ a, cut length n a = x := ⟨_,cut_extend length n x⟩
    change jetProduct length B n (cut length n x) (cut length n y) ∈ L.map _
    rw [h]
    exact ⟨_,A.left _ _ hy,rfl⟩
  right x z hx := by
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨z,rfl⟩ : ∃ a, cut length n a = z := ⟨_,cut_extend length n z⟩
    change jetProduct length B n (cut length n x) (cut length n z) ∈ L.map _
    rw [h]
    exact ⟨_,A.right _ _ hx,rfl⟩

def stageBilin (n : ℕ) (h : Compatible length B n) : Bilin k (Stage length L n) :=
  (jetIdeal length B A n h).quotient

theorem stage_mul_mk (n : ℕ) (h : Compatible length B n) (x y : S → k) :
    (stageBilin length B A n h).mul (finiteClass length L n x) (finiteClass length L n y) =
      finiteClass length L n (B.mul x y) := by
  change (jetIdeal length B A n h).mul ((L.map (cut length n)).mkQ (cut length n x))
    ((L.map (cut length n)).mkQ (cut length n y)) = _
  rw [Bilin.Two.mul_mk]
  exact congrArg (L.map (cut length n)).mkQ (h x y)

theorem finiteClass_surj (n : ℕ) : Function.Surjective (finiteClass length L n) := by
  intro x
  obtain ⟨y,rfl⟩ := (L.map (cut length n)).mkQ_surjective x
  exact ⟨extend length n y,congrArg (L.map (cut length n)).mkQ (cut_extend length n y)⟩

variable (h : ∀ n, Compatible length B n)

theorem stageMap_mul {m n : ℕ} (mn : m ≤ n) (x y : Stage length L n) :
    stageMap length L mn ((stageBilin length B A n (h n)).mul x y) =
      (stageBilin length B A m (h m)).mul (stageMap length L mn x) (stageMap length L mn y) := by
  obtain ⟨x,rfl⟩ := finiteClass_surj length (L:=L) n x
  obtain ⟨y,rfl⟩ := finiteClass_surj length (L:=L) n y
  rw [stage_mul_mk]
  exact (stage_mul_mk length B A m (h m) x y).symm

#print axioms stageBilin
#print axioms stageMap_mul
end HigherReconstruction.PCDual.GZ.JetQuotient

