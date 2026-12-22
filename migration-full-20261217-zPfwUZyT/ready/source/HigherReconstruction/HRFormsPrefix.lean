import HigherReconstruction.HRFormsPacking
import HigherReconstruction.HRFormsPackWords
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000
namespace Pieces
variable [CharZero k] (o : Weight.Labels I) (T : Series P W)
variable (x : (polyOps k o W).Zero n) {j b : ℕ}
variable (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u)

def formal (m r : ℕ) : (hochOps P W).AtZero m n :=
  ∑ z : Fin r → Fin j, pack T m (List.ofFn (u ∘ z))

include hu in
theorem formal_at (hf : f ≤ b) (r : ℕ) :
    coeff o T x m r f = formal T u m r f := by
  rw [formal,Finset.sum_apply]
  exact coeff_split o x T u hu hf r

include hu in
theorem formal_horizontal (hf : f ≤ b) (r : ℕ) :
    (hochOps P W).horizontalCut m n f (coeff o T x m r) =
    ∑ z : Fin r → Fin j, (hochOps P W).horizontalCut m n f (pack T m (List.ofFn (u ∘ z))) := by
  let A := hochOps P W
  have h : A.coord m n f (coeff o T x m r) = A.coord m n f (formal T u m r) :=
    formal_at o T x u hu hf r
  have e : A.horizontalCut m n f (coeff o T x m r) = A.horizontalCut m n f (formal T u m r) := by
    rw [Ops.horizontalCut,LinearMap.comp_apply,LinearMap.comp_apply,h]
  exact e.trans (map_sum _ _ _)

include hu in
theorem formal_vertical (hf : f ≤ b) (r : ℕ) :
    (hochOps P W).verticalCut m n f (coeff o T x m r) =
    ∑ z : Fin r → Fin j, (hochOps P W).verticalCut m n f (pack T m (List.ofFn (u ∘ z))) := by
  let A := hochOps P W
  have e : A.verticalCut m n f (coeff o T x m r) = A.verticalCut m n f (formal T u m r) := by
    cases f with
    | zero => rfl
    | succ d =>
      have h : A.coord m n d (coeff o T x m r) = A.coord m n d (formal T u m r) :=
        formal_at o T x u hu (show d≤b by omega) r
      rw [Ops.verticalCut,LinearMap.comp_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,LinearMap.comp_apply,h]
  exact e.trans (map_sum _ _ _)

include hu in
theorem formal_pair (hf : f ≤ b) (r l : ℕ) :
    (hochOps P W).quadraticCut m n f (coeff o T x m r) (coeff o T x m l) =
    ∑ z : Fin r → Fin j, ∑ w : Fin l → Fin j,
      (hochOps P W).quadraticCut m n f
        (pack T m (List.ofFn (u ∘ z))) (pack T m (List.ofFn (u ∘ w))) := by
  let A := hochOps P W
  have e : A.quadraticCut m n f (coeff o T x m r) (coeff o T x m l) =
      A.quadraticCut m n f (formal T u m r) (formal T u m l) := by
    simp only [Ops.quadraticCut,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : A.coord m n i.val (coeff o T x m r) = A.coord m n i.val (formal T u m r) :=
      formal_at o T x u hu (show i.val ≤ b by omega) r
    have g : A.coord m n (f-i.val) (coeff o T x m l) = A.coord m n (f-i.val) (formal T u m l) :=
      formal_at o T x u hu (show f-i.val ≤ b by omega) l
    simp only [Ops.pairCut,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,h,g]
  refine e.trans ?_
  simp only [formal,map_sum,LinearMap.sum_apply]
  exact Finset.sum_comm

include hu in
theorem formal_split (hf : f ≤ b) (s : Finset (Fin r)) :
    (hochOps P W).quadraticCut m n f (coeff o T x m s.card) (coeff o T x m (r-s.card)) =
    ∑ z : Fin r → Fin j, (hochOps P W).quadraticCut m n f
      (pack T m (splitAt (u ∘ z) s)) (pack T m (splitAt (u ∘ z) sᶜ)) := by
  rw [formal_pair o T x u hu hf]
  symm
  simpa only [List.map_ofFn,List.map_map,splitAt] using
    WordSum.split_sum (fun a c : List (Fin j) =>
      (hochOps P W).quadraticCut m n f (pack T m (a.map u)) (pack T m (c.map u))) s

#print axioms formal_horizontal
#print axioms formal_vertical
#print axioms formal_pair
#print axioms formal_split
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
