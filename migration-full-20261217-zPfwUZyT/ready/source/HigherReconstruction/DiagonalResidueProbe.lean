import HigherReconstruction.DiagonalResidueRing

/-!
# Reduction of genuine graded Hom into rows over S/I

The map is evaluation in a homogeneous target basis followed by the
actual quotient S → S/I. Its kernel is I times the *graded* Hom, and
every homogeneous family of residue rows lifts simultaneously. These
are constructive statements about this map, not dimension comparisons.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal DiagonalWeights
open DiagonalCurved DiagonalPowerBoxes DiagonalTower
open DiagonalRect (Frame homBasis hom_repr)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
  {M N : Type (max u v)} [AddCommGroup M] [Module (S k I) M] [Module (Coeff k I) M]
  [IsScalarTower (Coeff k I) (S k I) M] [AddCommGroup N] [Module (S k I) N]
  [Module (Coeff k I) N] [IsScalarTower (Coeff k I) (S k I) N]
  {p : S k I} {U : Object (Coeff k I) (S k I) M p} {V : Object (Coeff k I) (S k I) N p}
  (a : Frame U) (b : Frame V)

def test (i : b.idx) : N →ₗ[S k I] Bar k I := (modI k I).comp (b.b.coord i)

theorem test_apply (i : b.idx) (x : N) : test b i x = modI k I (b.b.repr x i) := rfl

theorem test_mem (i : b.idx) (n : ℤ) (x : N) (hx : x ∈ V.part n) :
    test b i x ∈ barPart k I (n+b.w i) := by
  rw [b.grade] at hx
  exact ⟨_,hx i,rfl⟩

omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem test_annihilates (n : ℤ) (f : (hom U V).X n)
    (hf : f ∈ idealPiece (hom U V) Finset.univ 0 n) (i : b.idx) (x : M) :
    test b i (f.val x) = 0 := by
  rw [test_apply,modI_zero]
  let L : (hom U V).X n →ₗ[Coeff k I] S k I :=
    ((b.b.coord i).restrictScalars _).comp
      (((LinearMap.applyₗ x : (M →ₗ[S k I] N) →ₗ[S k I] N).restrictScalars (Coeff k I)).comp (homPart U V n).subtype)
  exact cut_map L _ _ hf

include a in
theorem test_kernel (n : ℤ) (f : (hom U V).X n) :
    f ∈ idealPiece (hom U V) Finset.univ 0 n ↔ ∀ (i : b.idx) (x : M), test b i (f.val x) = 0 := by
  constructor
  · exact test_annihilates b n f
  · intro h
    apply (mem_cut ((homBasis a b).basis n) _ _ f).mpr
    intro ij
    change ((homBasis a b).basis n).repr f ij ∈ maximal k I
    rw [hom_repr]
    exact coeff_zero (h ij.val.1 (a.b ij.val.2)) _

theorem test_lift (n : ℤ) (g : b.idx → M →ₗ[S k I] Bar k I)
    (hg : ∀ i j, g i (a.b j) ∈ barPart k I (n+b.w i-a.w j)) :
    ∃ f : (hom U V).X n, ∀ (i : b.idx) (x : M), test b i (f.val x) = g i x := by
  have hex (i : b.idx) (j : a.idx) :
      ∃ s, Mono (n+b.w i-a.w j) s ∧ modI k I s = g i (a.b j) := hg i j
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
end HigherReconstruction.DiagonalResidue
