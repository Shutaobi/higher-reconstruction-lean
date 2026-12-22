import HigherReconstruction.HHCOSHomRaw
import HigherReconstruction.PeifferCountConvolution

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectSigns
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap
open ContactDescent.Small

universe u
variable {k J R : Type u} [Field k] [Ring R] [Algebra k R]
variable {Y : AlgebraDG k} (B : HomBasis Y)

def evalRows (f : List J → Letters k B.I) : Words k J →ₗ[k] Y.T :=
  B.ev.toLinearMap.comp (BarVariation.taylor f)

theorem evalRows_word (f : List J → Letters k B.I) (z : f [] = 0) (w : List J) :
    evalRows B f (word w) = B.ev (f w) := by
  change B.ev (BarVariation.taylor f (word w)) = _
  rw [taylor_word]
  cases w with
  | nil => exact congrArg (fun x : Letters k B.I => B.ev x) z.symm
  | cons a w => rfl

private theorem unaryRead (x : Letters k B.I) :
    B.ev (unary B.raw.m x) = -Y.d (B.ev x) := by
  have e : B.ev.toLinearMap.comp (unary B.raw.m) = -(Y.d.comp B.ev.toLinearMap) := by
    apply Finsupp.lhom_ext
    intro i c
    have hi : B.ev (unary B.raw.m (Finsupp.single i 1)) =
        -Y.d (B.ev (Finsupp.single i 1)) :=
      (congrArg (fun y : Letters k B.I => B.ev y) (unary_single B.raw.m i)).trans (B.unary i)
    rw [show Finsupp.single i c = c • Finsupp.single i (1:k) by
      rw [Finsupp.smul_single',mul_one],map_smul,map_smul]
    exact congrArg (fun y : Y.T => c • y) hi
  exact LinearMap.congr_fun e x

private theorem binaryRead (x y : Letters k B.I) (n : ℤ)
    (hx : ∀ i ∈ x.support, B.g i = n) :
    B.ev (Bridge.bil B.raw.m x y) = koszulSign k n • (B.ev x * B.ev y) := by
  have b (i j : B.I) : BarVariation.taylor B.raw.m (word [i,j]) =
      koszulSign k (B.g i) • B.mul (Finsupp.single i 1) (Finsupp.single j 1) :=
    taylor_word B.raw.m [i,j]
  change B.ev (BarVariation.taylor B.raw.m (letter x * letter y)) = _
  rw [signed_binary (BarVariation.taylor B.raw.m) B.g B.mul b,
    parityLetter_grade B.g n x hx]
  simp only [map_smul,LinearMap.smul_apply,B.ev_mul]

theorem nativeCoreAt_word (M : Model k J R) (f : List J → Letters k B.I)
    (G : Graded M.g B.g f) (z : f [] = 0) (w : List J) :
    B.ev (BarVariation.taylor B.raw.m (expand f (word w))) =
      -Y.d (evalRows B f (word w)) + DGSide.quadratic M.g (evalRows B f) (word w) := by
  have hom (v : List J) : ∀ i ∈ (f v).support, B.g i = degree M.g v := by
    by_cases h : v = []
    · subst v
      simp [z]
    · exact G v h
  calc
    B.ev (BarVariation.taylor B.raw.m (expand f (word w))) =
        -Y.d (B.ev (f w)) +
        ((splits w).map fun q => B.ev (Bridge.bil B.raw.m (f q.1) (f q.2))).sum := by
      rw [Bridge.at_word B.raw.m (fun l hl => B.raw.higher l hl) f z w]
      simp only [map_add,map_list_sum,List.map_map,Function.comp_def,unaryRead]
    _ = _ := by
      rw [DGSide.quadratic_word]
      simp only [evalRows_word B f z]
      apply congrArg (fun t : Y.T => -Y.d (B.ev (f w)) + t)
      apply congrArg List.sum
      apply List.map_congr_left
      intro q _
      exact binaryRead B (f q.1) (f q.2) (degree M.g q.1) (hom q.1)

theorem chain_iff_core (M : Model k J R) (f : List J → Letters k B.I)
    (G : Graded M.g B.g f) (z : f [] = 0) :
    (evalRows B f).comp M.b =
        -(Y.d.comp (evalRows B f)) + DGSide.quadratic M.g (evalRows B f) ↔
      ∀ w, B.ev (BarVariation.taylor B.raw.m (expand f (word w))) =
        evalRows B f (M.b (word w)) := by
  constructor
  · intro h w
    exact (nativeCoreAt_word B M f G z w).trans (LinearMap.congr_fun h (word w)).symm
  · intro h
    apply HHBarMap.ext_word
    intro w
    exact (h w).symm.trans (nativeCoreAt_word B M f G z w)

/-- The inverse on the original coefficients is the basis representation of p(w),
including unary words. The normalized empty value is essential for uniqueness. -/
theorem uniqueRowsOfTaylor (M : Model k J R) (p : Words k J →ₗ[k] Y.T)
    (hp : Taylor M Y.W Y.d p) :
    ∃! f : List J → Letters k B.I, f [] = 0 ∧ Graded M.g B.g f ∧ Strict M.u B.u₀ f ∧
      evalRows B f = p ∧ ∀ w, B.ev (BarVariation.taylor B.raw.m (expand f (word w))) =
        p (M.b (word w)) := by
  let f : List J → Letters k B.I := fun w => B.b.repr (p (word w))
  have read (w : List J) : B.ev (f w) = p (word w) := B.b.repr.symm_apply_apply _
  have z : f [] = 0 := by
    apply B.ev.injective
    exact (read []).trans (hp.empty.trans (map_zero B.ev).symm)
  have G : Graded M.g B.g f := by
    intro w _ i hi
    exact add_right_cancel (B.support (hp.grade w) i hi)
  have U : Strict M.u B.u₀ f := by
    refine ⟨B.ev.injective ((read [M.u]).trans (hp.unit.trans B.one_ev.symm)), ?_⟩
    intro w hu hw
    exact B.ev.injective ((read w).trans ((hp.strict w hu hw).trans (map_zero B.ev).symm))
  have E : evalRows B f = p :=
    HHBarMap.ext_word fun w => (evalRows_word B f z w).trans (read w)
  refine ⟨f, ⟨z,G,U,E,?_⟩, ?_⟩
  · intro w
    have eq := nativeCoreAt_word B M f G z w
    rw [E] at eq
    exact eq.trans (LinearMap.congr_fun hp.chain (word w)).symm
  · intro g hg
    obtain ⟨z',_,_,E',_⟩ := hg
    funext w
    apply B.ev.injective
    exact (evalRows_word B g z' w).symm.trans ((LinearMap.congr_fun E' (word w)).trans (read w).symm)

/-- A zero dg target has no basis containing a nonzero unit. Deal with its
native strict-unital Taylor space directly, without adding a target restriction. -/
theorem subsingletonTarget (M : Model k J R) (Y : AlgebraDG k) [Subsingleton Y.T] :
    ∃! p : Words k J →ₗ[k] Y.T, Taylor M Y.W Y.d p := by
  refine ⟨0, ?_, ?_⟩
  · refine ⟨Subsingleton.elim _ _, ?_, Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    · intro w
      exact (Y.W _).zero_mem
    · apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
  · intro p _
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

#print axioms nativeCoreAt_word
#print axioms chain_iff_core
#print axioms uniqueRowsOfTaylor
#print axioms subsingletonTarget

end HigherReconstruction.HHPrimitive.COS.OneObjectSigns
