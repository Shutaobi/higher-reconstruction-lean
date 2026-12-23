import HigherReconstruction.PaperJoins.Sec053OriginalLHLiteralWindowRows
import HigherReconstruction.PeifferWindowAdjoin

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

/-- A degree-preserving strict map commutes with the actual coefficient
projections; no assumption of a chosen homogeneous inverse. -/
private theorem samePhysicalProjection53 (X Y : COS.AlgebraDG k)
    (f : StrictDG X.W X.d Y.W Y.d) (i : ℤ) (x : X.T) :
    f.alg (X.projection i x) = Y.projection i (f.alg x) := by
  let a := f.alg.toLinearMap.comp (X.projection i)
  let b := (Y.projection i).comp f.alg.toLinearMap
  have K : (⨆ j, X.W j) ≤ LinearMap.ker (a-b) := by
    apply iSup_le
    intro j z hz
    change f.alg (X.projection i z) - Y.projection i (f.alg z) = 0
    by_cases e : j = i
    · subst j
      rw [X.hit hz, Y.hit (f.grade hz), sub_self]
    · rw [X.miss e hz, Y.miss e (f.grade hz), map_zero, sub_self]
  have top : (⨆ j, X.W j) = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp X.valid.grading).2
  rw [top] at K
  exact sub_eq_zero.mp (K (show x ∈ (⊤ : Submodule k X.T) from Submodule.mem_top))

variable (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

/-- The actual chain-level inverse to the words→original first window map.
It reads even a noncycle representing a binary Taylor correction. -/
def originalPhysicalWindowInverse53 :
    StrictDG (window W).W (window W).d (wordsDG W).W (wordsDG W).d := by
  let B := wordsDG W
  let Y := window W
  let h := (wordsEdge W).f
  let e : B.T ≃ₐ[k] Y.T := AlgEquiv.ofBijective h.alg (wordsEdge_bij W)
  have read (y : Y.T) : h.alg (e.symm y) = y := e.apply_symm_apply y
  refine ⟨e.symm.toAlgHom, ?_, ?_⟩
  · intro i y hy
    let x := e.symm y
    have p : B.projection i x = x := by
      apply (wordsEdge_bij W).injective
      calc
        h.alg (B.projection i x) = Y.projection i (h.alg x) :=
          samePhysicalProjection53 B Y h i x
        _ = h.alg x := by rw [show h.alg x = y from read y, Y.hit hy]
    have mem : B.projection i x ∈ B.W i :=
      ((DirectSum.component k ℤ (fun j => B.W j) i)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap B.W) B.valid.grading).symm x)).property
    exact (congrArg (fun v : B.T => v ∈ B.W i) p).mp mem
  · intro y
    apply (wordsEdge_bij W).injective
    change h.alg (e.symm (Y.d y)) = h.alg (B.d (e.symm y))
    rw [read, h.chain, read]

private theorem roundtripPhysical53 :
    (originalPhysicalWindowInverse53 W).thenMap (wordsEdge W).f =
      StrictDG.ident (window W).W (window W).d := by
  apply StrictDG.ext
  intro y
  exact (AlgEquiv.ofBijective (wordsEdge W).f.alg (wordsEdge_bij W)).apply_symm_apply y

private theorem roundtripPhysicalH53 (i : ℤ) (x : COS.H (window W) i) :
    (wordsEdge W).equiv i ((originalPhysicalWindowInverse53 W).onH i x) = x := by
  change (wordsEdge W).f.onH i ((originalPhysicalWindowInverse53 W).onH i x) = x
  rw [← StrictDG.thenMap_H, roundtripPhysical53, StrictDG.ident_H]

theorem originalPhysicalWindowEven53 (x : COS.H (window W) 0) :
    COS.project (Kernel.algebra (balanced W)) ((originalPhysicalWindowInverse53 W).onH 0 x)
      = windowH0 W x := by
  rw [← wordsEdge_zero W, roundtripPhysicalH53]

theorem originalPhysicalWindowOdd53 (m : LinearMap.ker (balanced W).bd) :
    (originalPhysicalWindowInverse53 W).onH (-1) (windowHminus W m) =
      Edges.kernelClass (balanced W) m := by
  apply ((wordsEdge W).equiv (-1)).injective
  exact (roundtripPhysicalH53 W (-1) (windowHminus W m)).trans (wordsEdge_odd W m).symm

variable (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- Values in the genuine two-term dg ring (crossed multiplication), not
in cohomology and not the componentwise product of the underlying modules. -/
def originalLHPhysicalRows53 : Words k F.frame.I →ₗ[k] (wordsDG W).T :=
  (originalPhysicalWindowInverse53 W).alg.toLinearMap.comp (originalWindowRows53 W F)

theorem originalLHPhysicalRows_taylor53 :
    COS.Taylor (originalPeifferMinimal51 W F) (wordsDG W).W (wordsDG W).d
      (originalLHPhysicalRows53 W F) := by
  let g := originalPhysicalWindowInverse53 W
  let p := originalWindowRows53 W F
  have t := originalWindowRows_taylor53 W F
  change COS.Taylor _ _ _ (g.alg.toLinearMap.comp p)
  refine ⟨?_, fun w => g.grade (t.grade w), ?_, ?_, ?_⟩
  · exact (congrArg g.alg t.empty).trans (map_zero _)
  · exact (congrArg g.alg t.unit).trans (map_one _)
  · intro w hw len
    exact (congrArg g.alg (t.strict w hw len)).trans (map_zero _)
  · have chain : g.alg.toLinearMap.comp (window W).d = (wordsDG W).d.comp g.alg.toLinearMap :=
      LinearMap.ext g.chain
    have ht : p.comp (originalPeifferMinimal51 W F).b =
        -((window W).d.comp p) + quadratic (originalPeifferMinimal51 W F).g p := t.chain
    rw [LinearMap.comp_assoc,ht,LinearMap.comp_add,LinearMap.comp_neg,
      quadratic_map,← LinearMap.comp_assoc,chain,LinearMap.comp_assoc]

#print axioms originalPhysicalWindowEven53
#print axioms originalPhysicalWindowOdd53
#print axioms originalLHPhysicalRows_taylor53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end
