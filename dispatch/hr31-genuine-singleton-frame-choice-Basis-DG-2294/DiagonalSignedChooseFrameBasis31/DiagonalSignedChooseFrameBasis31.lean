import HigherReconstruction.HHBarCharBiModule
import HigherReconstruction.HHBarCharIndex

/-! An actual homogeneous basis for any given dg algebra. Every degree is
treated independently, even for an infinite-dimensional unbounded U. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
open BarTriangular
universe u v
variable {k : Type u} [Field k]
variable (U : DiagonalDGA.Algebra.{u,max u v} k)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

abbrev IndexAt31 (p : ℤ) := Module.Basis.ofVectorSpaceIndex k (U.c.X p)
abbrev BasisIndex31 := Σ p : ℤ, IndexAt31 U p
abbrev basis31 (p : ℤ) := Module.Basis.ofVectorSpace k (U.c.X p)
abbrev Carrier31 := Letters k (BasisIndex31 U)

def grade31 (i : BasisIndex31 U) : ℤ := i.1-1

def encode31 (p : ℤ) : U.c.X p →ₗ[k] Carrier31 U :=
  (Finsupp.lmapDomain k k (Sigma.mk p)).comp (basis31 U p).repr.toLinearMap

theorem encode31_basis (p : ℤ) (i : IndexAt31 U p) :
    encode31 U p (basis31 U p i) = Finsupp.single ⟨p,i⟩ 1 := by
  let ins : IndexAt31 U p → BasisIndex31 U := fun j => ⟨p,j⟩
  change Finsupp.lmapDomain k k ins ((basis31 U p).repr (basis31 U p i)) = _
  rw [Module.Basis.repr_self,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem encode31_support (p : ℤ) (x : U.c.X p) {i : BasisIndex31 U}
    (hi : i ∈ (encode31 U p x).support) : i.1=p := by
  classical
  change i ∈ (Finsupp.lmapDomain k k (Sigma.mk p) ((basis31 U p).repr x)).support at hi
  rw [Finsupp.lmapDomain_apply] at hi
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
  exact congrArg Sigma.fst e.symm

theorem encode31_grade (p : ℤ) (x : U.c.X p) : Grade (grade31 U) (p-1) (encode31 U p x) := by
  intro i hi
  exact congrArg (·-1) (encode31_support U p x hi)

def valueAt31 (p : ℤ) (i : BasisIndex31 U) : U.c.X p :=
  if h : i.1=p then h ▸ basis31 U i.1 i.2 else 0

def decodeAt31 (p : ℤ) : Carrier31 U →ₗ[k] U.c.X p :=
  Finsupp.linearCombination k (valueAt31 U p)

theorem decodeAt31_encode31 (p : ℤ) (x : U.c.X p) :
    decodeAt31 U p (encode31 U p x) = x := by
  have h : (decodeAt31 U p).comp (encode31 U p) = LinearMap.id := by
    apply (basis31 U p).ext
    intro i
    rw [LinearMap.comp_apply, encode31_basis, decodeAt31, Finsupp.linearCombination_single,
      one_smul, LinearMap.id_apply]
    simp [valueAt31]
  exact DFunLike.congr_fun h x

theorem encode31_injective (p : ℤ) : Function.Injective (encode31 U p) :=
  (show Function.LeftInverse (decodeAt31 U p) (encode31 U p) from decodeAt31_encode31 U p).injective

def selected31 (p : ℤ) (a : Carrier31 U) : Carrier31 U :=
  a.filter (fun i : BasisIndex31 U => i.1=p)

theorem encode31_selects (p : ℤ) (a : Carrier31 U) : ∃ x : U.c.X p, encode31 U p x = selected31 U p a := by
  induction a using Finsupp.induction_linear with
  | zero =>
      refine ⟨0,?_⟩
      rw [map_zero,selected31,Finsupp.filter_zero]
  | add a b ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      refine ⟨x+y,?_⟩
      rw [map_add,hx,hy]
      exact Finsupp.filter_add.symm
  | single i c =>
      rcases i with ⟨j,i⟩
      by_cases h : j=p
      · subst j
        refine ⟨c • basis31 U p i,?_⟩
        rw [selected31,Finsupp.filter_single_of_pos _ (by rfl),map_smul,encode31_basis,
          Finsupp.smul_single,smul_eq_mul,mul_one]
      · refine ⟨0,?_⟩
        rw [selected31,Finsupp.filter_single_of_neg _ (by exact h),map_zero]

theorem selected31_eq (p : ℤ) (a : Carrier31 U)
    (h : ∀ i ∈ a.support, i.1=p) : selected31 U p a = a := by
  apply Finsupp.ext
  intro i
  rw [selected31,Finsupp.filter_apply]
  split
  · rfl
  · rename_i he
    exact (Finsupp.notMem_support_iff.mp (fun hi => he (h i hi))).symm

theorem encode31_onto (p : ℤ) {a : Carrier31 U} (ha : Grade (grade31 U) (p-1) a) :
    ∃ x : U.c.X p, encode31 U p x = a := by
  obtain ⟨x,hx⟩ := encode31_selects U p a
  refine ⟨x,hx.trans (selected31_eq U p a (fun j hj => ?_))⟩
  have he := ha j hj
  change j.1-1=p-1 at he
  omega

#print axioms encode31_basis
#print axioms encode31_grade
#print axioms decodeAt31_encode31
#print axioms encode31_injective
#print axioms encode31_onto
end HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
end
