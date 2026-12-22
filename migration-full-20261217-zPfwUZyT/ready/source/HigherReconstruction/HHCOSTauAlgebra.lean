import HigherReconstruction.HHCOSPath

/-!
# Good connective truncation without a choice of basis

The algebra is generated as a vector space by all negative homogeneous
pieces together with the cycles in degree zero. In particular the
degree-zero term is *not* the entire module of degree-zero elements.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


namespace AlgebraDG
variable (X : AlgebraDG k)

def projection (i : ℤ) : X.T →ₗ[k] X.T :=
  (X.W i).subtype.comp ((DirectSum.component k ℤ (fun j => X.W j) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap X.W) X.valid.grading).symm.toLinearMap)

theorem hit {i : ℤ} {x : X.T} (hx : x ∈ X.W i) :
    X.projection i x = x :=
  congrArg (fun z : X.W i => z.val)
    (X.valid.grading.ofBijective_coeLinearMap_of_mem hx)

theorem miss {i j : ℤ} (ne : j ≠ i) {x : X.T} (hx : x ∈ X.W j) :
    X.projection i x = 0 :=
  congrArg (fun z : X.W i => z.val)
    (X.valid.grading.ofBijective_coeLinearMap_of_mem_ne ne hx)

theorem d_one : X.d 1 = 0 := by
  have h := X.valid.leibniz X.valid.unit 1
  rw [mul_one,mul_one,one_mul,sign_zero,one_smul] at h
  exact (add_left_cancel ((add_zero (X.d 1)).trans h)).symm

def piece (i : ℤ) : Submodule k X.T :=
  X.W i ⊓ (if i < 0 then ⊤ else if i = 0 then LinearMap.ker X.d else ⊥)

theorem piece_mem {i : ℤ} {x : X.T} :
    x ∈ X.piece i ↔ x ∈ X.W i ∧ (i = 0 → X.d x = 0) ∧ (0 < i → x = 0) := by
  rcases lt_trichotomy i 0 with hi|hi|hi
  · simp [piece,hi,hi.ne,not_lt_of_ge hi.le]
  · subst i
    simp [piece]
  · simp [piece,not_lt_of_ge hi.le,hi.ne',hi]
    rintro rfl
    exact Submodule.zero_mem _

theorem piece_unit : (1:X.T) ∈ X.piece 0 :=
  X.piece_mem.mpr ⟨X.valid.unit,fun _ => X.d_one,fun h => (lt_irrefl _ h).elim⟩

theorem piece_mul {i j : ℤ} {x y : X.T} (hx : x ∈ X.piece i) (hy : y ∈ X.piece j) :
    x*y ∈ X.piece (i+j) := by
  obtain ⟨u,du,zu⟩ := X.piece_mem.mp hx
  obtain ⟨v,dv,zv⟩ := X.piece_mem.mp hy
  by_cases hi : 0 < i
  · rw [zu hi,zero_mul]
    exact Submodule.zero_mem _
  by_cases hj : 0 < j
  · rw [zv hj,mul_zero]
    exact Submodule.zero_mem _
  refine X.piece_mem.mpr ⟨X.valid.product u v,?_,by omega⟩
  intro eq
  rw [X.valid.leibniz u,du (by omega),dv (by omega),zero_mul,mul_zero,smul_zero,zero_add]

theorem piece_d {i : ℤ} {x : X.T} (hx : x ∈ X.piece i) : X.d x ∈ X.piece (i+1) := by
  obtain ⟨u,du,zu⟩ := X.piece_mem.mp hx
  refine X.piece_mem.mpr ⟨X.valid.shift u,fun _ => X.valid.square x,?_⟩
  intro pos
  by_cases hi : i = 0
  · exact du hi
  rw [zu (by omega),map_zero]

def space : Submodule k X.T := ⨆ i, X.piece i

theorem piece_le (i : ℤ) : X.piece i ≤ X.space := le_iSup _ i

theorem space_mul {x y : X.T} (hx : x ∈ X.space) (hy : y ∈ X.space) : x*y ∈ X.space := by
  have e : X.space ≤ X.space.comap ((LinearMap.mul k X.T).flip y) := by
    apply iSup_le
    intro i a ha
    have f : X.space ≤ X.space.comap (LinearMap.mul k X.T a) := by
      apply iSup_le
      intro j b hb
      exact X.piece_le (i+j) (X.piece_mul ha hb)
    exact f hy
  exact e hx

def sub : Subalgebra k X.T where
  carrier := X.space
  zero_mem' := Submodule.zero_mem _
  one_mem' := X.piece_le 0 X.piece_unit
  add_mem' := Submodule.add_mem _
  mul_mem' := X.space_mul
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (X.piece_le 0 X.piece_unit)

theorem space_d : X.space ≤ X.space.comap X.d := by
  apply iSup_le
  intro i x hx
  exact X.piece_le _ (X.piece_d hx)

end AlgebraDG

end HigherReconstruction.HHPrimitive.COS
