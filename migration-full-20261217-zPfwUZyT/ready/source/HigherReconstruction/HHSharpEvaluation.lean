import HigherReconstruction.HHSharpResolution

/-!
# The graded dual of the cells is the Hom into the simple residue module

In particular finite support in a fixed degree is not silently imposed
on a cochain when there are infinitely many generators of that degree.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace Cells
variable (C : Cells P I) (H : C.Exact)

abbrev Index (p : ℤ) := {j : Option I // C.w j = -p}
abbrev Cochains (p : ℤ) := resolvedCochains (C.resolution H) (scalar C.residue) p

def evaluate (p : ℤ) : C.Cochains H p →ₗ[k] (C.Index p → k) where
  toFun f i := f.val (Finsupp.single i.val 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cochain_single {p : ℤ} (f : C.Cochains H p) (j : Option I) (q : Q) :
    f.val (Finsupp.single j q) = C.residue (P.π q) * f.val (Finsupp.single j 1) := by
  have e := f.property.1 (Finsupp.single j 1) q
  change f.val ((Free.right k Q _).act q (Finsupp.single j 1)) = _ at e
  rw [Free.right_single,one_mul] at e
  exact e

theorem evaluate_injective (p : ℤ) : Function.Injective (C.evaluate H p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply Subtype.ext
  change (f.val : (Option I →₀ Q) →ₗ[k] k) = 0
  apply Finsupp.lhom_ext
  intro j q
  have z : f.val (Finsupp.single j 1) = 0 := by
    by_cases e : C.w j = -p
    · exact congrFun h ⟨j,e⟩
    · exact f.property.2 (C.w j) e _ (Free.gen_mem P C.w j)
  exact (cochain_single C H f j q).trans (by rw [z,mul_zero]; rfl)

theorem evaluate_surjective (p : ℤ) : Function.Surjective (C.evaluate H p) := by
  intro r
  let y (j : Option I) := if g : C.w j = -p then r ⟨j,g⟩ else 0
  let Y := concentrated P (scalar C.residue)
  have grade (j : Option I) : y j ∈ Y.weight (C.w j+p) := by
    change y j ∈ if C.w j+p = 0 then (⊤ : Submodule k k) else ⊥
    by_cases e : C.w j = -p
    · rw [e,neg_add_cancel,if_pos rfl];trivial
    · rw [if_neg (by omega),Submodule.mem_bot]
      exact dif_neg e
  have mem : Free.extend Y.action y ∈ C.Cochains H p := by
    refine ⟨Free.extend_right Y.action y,?_⟩
    intro i hi z hz
    have g := Free.extend_grade C.w y Y grade (j:=i) (x:=z) hz
    change Free.extend Y.action y z ∈ if i+p = 0 then (⊤ : Submodule k k) else ⊥ at g
    rw [if_neg (by omega),Submodule.mem_bot] at g
    exact g
  refine ⟨⟨_,mem⟩,?_⟩
  funext j
  change Free.extend Y.action y (Finsupp.single j.val 1) = r j
  rw [Free.extend_gen]
  exact dif_pos j.property

def evaluation (p : ℤ) : C.Cochains H p ≃ₗ[k] (C.Index p → k) :=
  LinearEquiv.ofBijective _ ⟨C.evaluate_injective H p,C.evaluate_surjective H p⟩

theorem precompose_zero {p : ℤ} (f : C.Cochains H p) (x : Option I →₀ Q) :
    f.val (C.δ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ r s => rw [map_add,map_add,r,s,add_zero]
  | single i a =>
    rw [δ_single,cochain_single C H f,map_mul,map_mul]
    cases i with
    | none => rw [b,map_zero,map_zero,zero_mul,zero_mul]
    | some j => rw [b,C.aug,zero_mul,zero_mul]

theorem differential_zero (p : ℤ) : (linearResolved (C.resolution H) (scalar C.residue)).d p = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change koszulSign k (p+1) • f.val (C.δ x) = 0
  rw [C.precompose_zero H,smul_zero]

end Cells

end HigherReconstruction.HHSharp
