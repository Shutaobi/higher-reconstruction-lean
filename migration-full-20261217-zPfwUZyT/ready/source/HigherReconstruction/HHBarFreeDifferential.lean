import HigherReconstruction.HHBarFree
import HigherReconstruction.BarDesuspension

/-!
# §4 (4.2): the full Q-linear Hom differential, computed on generators

Fix b₁(sx) = -s(dx) and b₂(sx,sy) = (-1)^|sx| s(xy). The input bar's
rightmost multiplication is genuine multiplication in Q and not initially
an action of R. Projection of Q to R kills the rightmost differential.
Our convention for the right-module Hom complex is dF = -(-1)^p F d
since T has zero differential. This factor is retained explicitly.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S) (W : RightAct k R T)

/-- Input boundary of (s ⊗ [w]) ⊗ q in a free term of the Q-bar.
All formulas on words are before the quotient by degenerate words. -/
noncomputable def basisBoundary (s : S) (w : List A) (q : Q) : FreeTerm k A S Q :=
  ((s ⊗ₜ[k] M.b (word w)) ⊗ₜ[k] q) +
    (match w with
      | [] => 0
      | a :: r => ((U.act (M.proj (Finsupp.single a 1)) s) ⊗ₜ[k] word r) ⊗ₜ[k] q) -
    (match w.reverse with
      | [] => 0
      | a :: r => koszulSign k (degree M.g r.reverse) •
        ((s ⊗ₜ[k] word r.reverse) ⊗ₜ[k] (P.unsuspend (Finsupp.single a 1) * q))) +
    koszulSign k (degree M.g w) • ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.dQ q)

theorem extendQ_boundary (p : ℤ) (ψ : barCochains k S T M.g M.u p)
    (s : S) (w : List A) (q : Q) :
    extendQ P W ψ.val (basisBoundary P U s w q) =
      extendQ P W (barD U W M p ψ).val ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) := by
  have left : extendQ P W ψ.val
      (match w with
      | [] => 0
      | a :: r => ((U.act (M.proj (Finsupp.single a 1)) s) ⊗ₜ[k] word r) ⊗ₜ[k] q) =
      W.act (P.π q) (match w with
      | [] => 0
      | a :: r => ψ.val ((U.act (M.proj (Finsupp.single a 1)) s) ⊗ₜ[k] word r)) := by
    cases w <;> simp only [map_zero,extendQ_apply]
  have right : extendQ P W ψ.val
      (match w.reverse with
      | [] => 0
      | a :: r => koszulSign k (degree M.g r.reverse) •
        ((s ⊗ₜ[k] word r.reverse) ⊗ₜ[k] (P.unsuspend (Finsupp.single a 1) * q))) =
      W.act (P.π q) (match w.reverse with
      | [] => 0
      | a :: r => koszulSign k (degree M.g r.reverse) •
         W.act (M.proj (Finsupp.single a 1)) (ψ.val (s ⊗ₜ[k] word r.reverse))) := by
    cases w.reverse <;> simp only [map_zero,map_smul,extendQ_apply,map_mul,P.proj,W.mul]
  unfold basisBoundary
  rw [map_add, map_sub, map_add, map_smul, extendQ_apply, left, right,
    extendQ_apply, P.π_dQ, map_zero, LinearMap.zero_apply, smul_zero, add_zero, extendQ_apply,
    barD_formula, map_sub, map_add]
  cases w with
  | nil => rfl
  | cons a l => cases h : (a :: l).reverse <;> rfl

/-- A concrete linear operator on the subspace of normalized right-Q maps.
Its intrinsic precomposition formula below characterizes its values on a
spanning family, hence on the whole algebraic tensor product. -/
noncomputable def homD (p : ℤ) :
    freeCochains P W S p →ₗ[k] freeCochains P W S (p+1) :=
  koszulSign k (p+1) •
    (freeIso P W S (p+1)).toLinearMap.comp
      ((barD U W M p).comp (freeIso P W S p).symm.toLinearMap)

theorem homD_extend (p : ℤ) (ψ : barCochains k S T M.g M.u p) :
    homD P U W p (freeIso P W S p ψ) =
      koszulSign k (p+1) • freeIso P W S (p+1) (barD U W M p ψ) := by
  simp [homD]

theorem homD_basis (p : ℤ) (F : freeCochains P W S p)
    (s : S) (w : List A) (q : Q) :
    (homD P U W p F).val ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) =
      koszulSign k (p+1) • F.val (basisBoundary P U s w q) := by
  obtain ⟨ψ,rfl⟩ := (freeIso P W S p).surjective F
  rw [homD_extend]
  change koszulSign k (p+1) • extendQ P W (barD U W M p ψ).val ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) =
    koszulSign k (p+1) • extendQ P W ψ.val (basisBoundary P U s w q)
  rw [extendQ_boundary]

theorem homD_square (p : ℤ) (F : freeCochains P W S p) :
    homD P U W (p+1) (homD P U W p F) = 0 := by
  obtain ⟨ψ,rfl⟩ := (freeIso P W S p).surjective F
  rw [homD_extend,map_smul,homD_extend,barD_sq,map_zero,smul_zero,smul_zero]

/-- This is not just numerical agreement on the representatives: a linear
map out of the full free term is determined by its values on these triples. -/
theorem free_ext {F G : OnFree k A S T Q}
    (h : ∀ s w q, F ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = G ((s ⊗ₜ[k] word w) ⊗ₜ[k] q)) :
    F = G := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro q
  let L := F.comp ((TensorProduct.mk k (S ⊗[k] Words k A) Q).flip q)
  let L' := G.comp ((TensorProduct.mk k (S ⊗[k] Words k A) Q).flip q)
  have e : L = L' := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro s
    apply ext_word
    exact fun w => h s w q
  exact LinearMap.congr_fun e x

theorem homD_unique (p : ℤ) (F : freeCochains P W S p) (G : OnFree k A S T Q)
    (pre : ∀ s w q, G ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) =
        koszulSign k (p+1) • F.val (basisBoundary P U s w q)) :
    G = (homD P U W p F).val :=
  free_ext fun s w q => (pre s w q).trans (homD_basis P U W p F s w q).symm

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.homD_basis
#print axioms HigherReconstruction.HHBarMap.homD_square
#print axioms HigherReconstruction.HHBarMap.homD_unique

