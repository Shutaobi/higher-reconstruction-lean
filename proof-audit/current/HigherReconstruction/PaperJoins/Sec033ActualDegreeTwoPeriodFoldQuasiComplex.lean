import HigherReconstruction.DiagonalTowerComplex

/-! Remark3.3: fold the SAME integer dg complex acted on by the fixed
central invertible degree-two period to degrees 0 and 1. The transport
uses multiplication by that period (up); no choice of quasi-isomorphic
replacement or mere cohomology mark is made. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v
variable {k : Type u} [Field k]
variable {D E : Cochain.{u,v} k}
set_option maxHeartbeats 900000

/-- Degreewise isomorphisms of the genuine graded period-module, given
by multiplication by the same invertible u. HEq only expresses the
canonical transport between the two equal integer target degrees. -/
structure ActualDegreeTwoPeriod33 (D : Cochain.{u,v} k) where
  up : ∀ n : ℤ, D.X n ≃ₗ[k] D.X (n+2)
  commute : ∀ n (x : D.X n), HEq (D.d (n+2) (up n x)) (up (n+1) (D.d n x))

def ActualDegreeTwoPeriod33.evenDiff (_P : ActualDegreeTwoPeriod33 D) : D.X 0 →ₗ[k] D.X 1 := D.d 0

def ActualDegreeTwoPeriod33.oddDiff (P : ActualDegreeTwoPeriod33 D) : D.X 1 →ₗ[k] D.X 0 :=
  (P.up 0).symm.toLinearMap.comp (D.d 1)

theorem ActualDegreeTwoPeriod33.odd_even33 (P : ActualDegreeTwoPeriod33 D) (x : D.X 0) :
    P.oddDiff (P.evenDiff x) = 0 := by
  change (P.up 0).symm (D.d 1 (D.d 0 x)) = 0
  have he : D.d 1 (D.d 0 x) = 0 := D.dd 0 x
  rw [he,map_zero]

theorem ActualDegreeTwoPeriod33.even_odd33 (P : ActualDegreeTwoPeriod33 D) (x : D.X 1) :
    P.evenDiff (P.oddDiff x) = 0 := by
  change D.d 0 ((P.up 0).symm (D.d 1 x))=0
  apply (P.up 1).injective
  have e : D.d 2 (P.up 0 ((P.up 0).symm (D.d 1 x))) =
      P.up 1 (D.d 0 ((P.up 0).symm (D.d 1 x))) :=
    eq_of_heq (P.commute 0 ((P.up 0).symm (D.d 1 x)))
  have he : D.d 2 (D.d 1 x) = 0 := D.dd 1 x
  rw [←e,LinearEquiv.apply_symm_apply,he,map_zero]

/-- The original boundary from degree -1 folds to exactly the actual
odd-row differential, without altering the cohomology. -/
theorem ActualDegreeTwoPeriod33.oddDiff_previous33 (P : ActualDegreeTwoPeriod33 D)
    (x : D.X (-1)) : P.oddDiff (P.up (-1) x) = D.d (-1) x := by
  change (P.up 0).symm (D.d 1 (P.up (-1) x)) = D.d (-1) x
  have h : D.d 1 (P.up (-1) x) = P.up 0 (D.d (-1) x) :=
    eq_of_heq (P.commute (-1) x)
  rw [h,LinearEquiv.symm_apply_apply]

/-- Actual given strict period-linear chain map, on every integer
component rather than just the classes of u. -/
def RespectsDegreeTwoPeriod33 (P : ActualDegreeTwoPeriod33 D)
    (Q : ActualDegreeTwoPeriod33 E) (f : Chain D E) : Prop :=
  ∀ n (x : D.X n), f.app (n+2) (P.up n x) = Q.up n (f.app n x)

theorem fold_period_chain_even33 (P : ActualDegreeTwoPeriod33 D)
    (Q : ActualDegreeTwoPeriod33 E) (f : Chain D E) (x : D.X 0) :
    Q.evenDiff (f.app 0 x) = f.app 1 (P.evenDiff x) := f.comm 0 x

theorem fold_period_chain_odd33 (P : ActualDegreeTwoPeriod33 D)
    (Q : ActualDegreeTwoPeriod33 E) (f : Chain D E)
    (hf : RespectsDegreeTwoPeriod33 P Q f) (x : D.X 1) :
    Q.oddDiff (f.app 1 x) = f.app 0 (P.oddDiff x) := by
  change (Q.up 0).symm (E.d 1 (f.app 1 x)) =
    f.app 0 ((P.up 0).symm (D.d 1 x))
  apply (Q.up 0).injective
  rw [LinearEquiv.apply_symm_apply,f.comm,←hf 0,LinearEquiv.apply_symm_apply]
  rfl

/-- Exactly the cycle/boundary lift and detection conditions for the two
parity pieces of a genuinely folded dg complex. Both rows are specified,
so this is not an assertion about an arbitrary new folded object. -/
structure FoldedPeriodQuasi33 (P : ActualDegreeTwoPeriod33 D)
    (Q : ActualDegreeTwoPeriod33 E) (f : Chain D E) : Prop where
  lift0 : ∀ (y : E.X 0), Q.evenDiff y=0 →
    ∃ x : D.X 0, P.evenDiff x=0 ∧ ∃ w : E.X 1, f.app 0 x+Q.oddDiff w=y
  detect0 : ∀ (x : D.X 0), P.evenDiff x=0 →
    (∃ w : E.X 1,Q.oddDiff w=f.app 0 x) → ∃ a : D.X 1,P.oddDiff a=x
  lift1 : ∀ (y : E.X 1), Q.oddDiff y=0 →
    ∃ x : D.X 1, P.oddDiff x=0 ∧ ∃ w : E.X 0,f.app 1 x+Q.evenDiff w=y
  detect1 : ∀ (x : D.X 1), P.oddDiff x=0 →
    (∃ w : E.X 0,Q.evenDiff w=f.app 1 x) → ∃ a : D.X 0,P.evenDiff a=x

/-- Every original actual integer-degree quasi-isomorphism is quasi on
the concrete degree-0/degree-1 fold. Together with the true period-map
commutation above, this is precisely a quasi-isomorphism of the
2-periodic complexes. -/
theorem fold_period_quasi33 (P : ActualDegreeTwoPeriod33 D)
    (Q : ActualDegreeTwoPeriod33 E) (f : Chain D E) (hf : Quasi f) :
    FoldedPeriodQuasi33 P Q f := by
  constructor
  · intro y hy
    have hl := hf.lift (-1)
    obtain ⟨x,hx,w,hw⟩ := hl y hy
    refine ⟨x,hx,Q.up (-1) w,?_⟩
    rw [Q.oddDiff_previous33]
    exact hw
  · rintro x hx ⟨w,hw⟩
    have b : E.d (-1) ((Q.up (-1)).symm w) = f.app 0 x := by
      rw [←Q.oddDiff_previous33,LinearEquiv.apply_symm_apply]
      exact hw
    have hd := hf.detect (-1)
    obtain ⟨a,ha⟩ := hd x hx ⟨_,b⟩
    exact ⟨P.up (-1) a,(P.oddDiff_previous33 a).trans ha⟩
  · intro y hy
    have hy' : E.d 1 y = 0 := by
      apply (Q.up 0).symm.injective
      rw [map_zero]
      exact hy
    obtain ⟨x,hx,w,hw⟩ := hf.lift 0 y hy'
    refine ⟨x,?_,w,hw⟩
    change D.d 1 x=0 at hx
    change (P.up 0).symm (D.d 1 x)=0
    rw [hx,map_zero]
  · rintro x hx ⟨w,hw⟩
    have hx' : D.d 1 x=0 := by
      apply (P.up 0).symm.injective
      rw [map_zero]
      exact hx
    exact hf.detect 0 x hx' ⟨w,hw⟩

#print axioms ActualDegreeTwoPeriod33.odd_even33
#print axioms ActualDegreeTwoPeriod33.even_odd33
#print axioms fold_period_chain_odd33
#print axioms fold_period_quasi33
end HigherReconstruction.DiagonalTower
