import HigherReconstruction.DiagonalScalarTarget

/-!
# Arbitrary graded Hom on the true diagonal: coefficientwise reduction

The rows in P[u±] lift simultaneously and the kernel consists of the
base diagonal ideal times each finite free graded piece.
-/
namespace HigherReconstruction.DiagonalScalar
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedDiagonalRegularity
open DiagonalWeights DiagonalRegularCAR DiagonalCurved DiagonalRect DiagonalExterior
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower

variable [CharZero k]

theorem spec_cut (x : S k I) (hx : x ∈ cut (baseAxis (k := k) (I := I)) (S k I) Finset.univ) :
    spec k I x = 0 := by
  refine Submodule.smul_induction_on (p := fun x => spec k I x = 0) hx ?_ ?_
  · intro a ha y _
    rw [ideal,Finset.coe_univ,Set.image_univ] at ha
    have h : baseSpec a = 0 := by
      rw [← RingHom.mem_ker, baseSpec_kernel]
      exact ha
    change specialize (a • y) = 0
    rw [Algebra.smul_def,map_mul,specialize_put,h,AddMonoidAlgebra.single_zero,zero_mul]
  · intro a b ha hb
    rw [map_add,ha,hb,zero_add]

variable
  {M N : Type (max u v)} [AddCommGroup M] [Module (S k I) M] [Module (Coeff k I) M]
  [IsScalarTower (Coeff k I) (S k I) M] [AddCommGroup N] [Module (S k I) N]
  [Module (Coeff k I) N] [IsScalarTower (Coeff k I) (S k I) N]
  {p : S k I} {U : Object (Coeff k I) (S k I) M p} {V : Object (Coeff k I) (S k I) N p}
  (a : Frame U) (b : Frame V)

def test (i : b.idx) : N →ₗ[S k I] Target k I := (spec k I).comp (b.b.coord i)

omit [CharZero k] in
theorem test_apply (i : b.idx) (x : N) : test b i x = spec k I (b.b.repr x i) := rfl

omit [CharZero k] in
theorem test_mem (i : b.idx) (n : ℤ) (x : N) (hx : x ∈ V.part n) :
    test b i x ∈ monoSpace k I (n+b.w i) := by
  rw [b.grade] at hx
  exact spec_degree _ _ (hx i)

omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem test_annihilates (n : ℤ) (f : (hom U V).X n)
    (hf : f ∈ cut (baseAxis (k := k) (I := I)) ((hom U V).X n) Finset.univ) (i : b.idx) (x : M) :
    test b i (f.val x) = 0 := by
  rw [test_apply]
  apply spec_cut
  let L : (hom U V).X n →ₗ[Coeff k I] S k I :=
    ((b.b.coord i).restrictScalars _).comp
      (((LinearMap.applyₗ x : (M →ₗ[S k I] N) →ₗ[S k I] N).restrictScalars (Coeff k I)).comp (homPart U V n).subtype)
  exact cut_map (baseAxis (k := k) (I := I)) L _ hf

include a in
theorem test_kernel (n : ℤ) (f : (hom U V).X n) :
    f ∈ cut (baseAxis (k := k) (I := I)) ((hom U V).X n) Finset.univ ↔ ∀ (i : b.idx) (x : M), test b i (f.val x) = 0 := by
  constructor
  · exact test_annihilates b n f
  · intro h
    apply (mem_cut (baseAxis (k := k) (I := I)) ((homBasis a b).basis n) _ f).mpr
    intro ij
    change ((homBasis a b).basis n).repr f ij ∈ ideal (baseAxis (k := k) (I := I)) Finset.univ
    rw [hom_repr]
    exact spec_coeff (h ij.val.1 (a.b ij.val.2)) _

omit [CharZero k] in
theorem test_lift (n : ℤ) (g : b.idx → M →ₗ[S k I] Target k I)
    (hg : ∀ i j, g i (a.b j) ∈ monoSpace k I (n+b.w i-a.w j)) :
    ∃ f : (hom U V).X n, ∀ (i : b.idx) (x : M), test b i (f.val x) = g i x := by
  have hex (i : b.idx) (j : a.idx) :
      ∃ s, Mono (n+b.w i-a.w j) s ∧ spec k I s = g i (a.b j) :=
    ⟨_,lift_degree _ _ (hg i j),specialize_section _⟩
  choose s hs he using hex
  let f := a.b.constr (S k I) (fun j => b.b.equivFun.symm (fun i => s i j))
  have h (i : b.idx) (j : a.idx) : b.b.repr (f (a.b j)) i = s i j := by
    rw [show f (a.b j) = _ from Module.Basis.constr_basis _ _ _ _]
    exact congrFun (b.b.equivFun.apply_symm_apply (fun i => s i j)) i
  have hf : f ∈ homPart U V n := by
    rw [DiagonalRect.parts a b]
    intro i j
    rw [h]
    exact hs _ _
  refine ⟨⟨f,hf⟩,?_⟩
  intro i
  have heq : (test b i).comp f = g i := by
    apply a.b.ext
    intro j
    rw [LinearMap.comp_apply,test_apply,h,he]
  exact fun x => DFunLike.congr_fun heq x

#print axioms test_kernel
#print axioms test_lift
end
end HigherReconstruction.DiagonalScalar
