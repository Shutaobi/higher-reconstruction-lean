import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Logic.Equiv.Basic

/-! Pure dependent additive reindexing. Keep the reindex proof
abstract in its fibers so it need not unfold a geometric sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

def nativeActualCechIndexedAddEquiv {I J : Type*} {P : I → Type*} {Q : J → Type*}
    [∀ i, Add (P i)] [∀ j, Add (Q j)]
    (e : I ≃ J) (f : ∀ i, P i ≃+ Q (e i)) :
    (∀ i, P i) ≃+ (∀ j, Q j) where
  toEquiv := e.piCongr (fun i => (f i).toEquiv)
  map_add' x y := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change e.piCongr (fun k => (f k).toEquiv) (x + y) (e i) =
      e.piCongr (fun k => (f k).toEquiv) x (e i) + e.piCongr (fun k => (f k).toEquiv) y (e i)
    simp only [Equiv.piCongr_apply_apply]
    exact (f i).map_add (x i) (y i)

theorem nativeActualCechIndexedAddEquiv_read {I J : Type*} {P : I → Type*} {Q : J → Type*}
    [∀ i, Add (P i)] [∀ j, Add (Q j)] (e : I ≃ J)
    (f : ∀ i, P i ≃+ Q (e i)) (x : ∀ i, P i) (i : I) :
    nativeActualCechIndexedAddEquiv e f x (e i) = f i (x i) :=
  Equiv.piCongr_apply_apply e (fun k => (f k).toEquiv) x i

#print axioms nativeActualCechIndexedAddEquiv
#print axioms nativeActualCechIndexedAddEquiv_read
end HigherReconstruction.D5ActualAffine
end
