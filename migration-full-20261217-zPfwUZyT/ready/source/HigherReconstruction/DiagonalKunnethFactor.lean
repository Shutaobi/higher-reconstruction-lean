import HigherReconstruction.DiagonalKunnethProjection

/-! # Both factorwise projections preserve the algebraic tensor totalization -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}


def Place.prevL (i : Place (n+1)) : Place n := ⟨i.p-1,i.q,by have := i.sum;omega⟩
def Place.prevR (i : Place (n+1)) : Place n := ⟨i.p,i.q-1,by have := i.sum;omega⟩

theorem Place.prevL_l (i : Place (n+1)) : i.prevL.l = i := by
  cases i; simp [prevL,l]

theorem Place.prevR_r (i : Place (n+1)) : i.prevR.r = i := by
  cases i; simp [prevR,r]

variable (C D : Cochain.{u,v} k)

def projL (n : ℤ) : space C D n →ₗ[k] space C D n :=
  lift C D (fun i => (pure C D i).compl₁₂ (proj C i.p) LinearMap.id)
def projR (n : ℤ) : space C D n →ₗ[k] space C D n :=
  lift C D (fun i => (pure C D i).compl₁₂ LinearMap.id (proj D i.q))

theorem projL_pure (i : Place n) (x : C.X i.p) (y : D.X i.q) :
    projL C D n (pure C D i x y) = pure C D i (proj C i.p x) y := by
  rw [projL,lift_pure]
  rfl

theorem projR_pure (i : Place n) (x : C.X i.p) (y : D.X i.q) :
    projR C D n (pure C D i x y) = pure C D i x (proj D i.q y) := by
  rw [projR,lift_pure]
  rfl

def homL (n : ℤ) : space C D (n+1) →ₗ[k] space C D n :=
  lift C D (fun i => (pure C D i.prevL).compl₁₂ (down C (i.p-1) i.p (by omega)) LinearMap.id)

def homR (n : ℤ) : space C D (n+1) →ₗ[k] space C D n :=
  lift C D (fun i => (pure C D i.prevR).compl₁₂ LinearMap.id (twist i.p (down D (i.q-1) i.q (by omega))))

theorem homL_l (i : Place n) (x : C.X (i.p+1)) (y : D.X i.q) :
    homL C D n (pure C D i.l x y) = pure C D i (liftD C i.p x) y := by
  rw [homL,lift_pure]
  suffices ∀ p : ℤ, ∀ h : p+1=i.p+1, ∀ e : p+i.q=n,
      pure C D ⟨p,i.q,e⟩ (down C p (i.p+1) h x) y = pure C D i (liftD C i.p x) y from
    this (i.p+1-1) (by omega) (by have := i.sum;omega)
  intro p h e
  obtain rfl : p=i.p := by omega
  cases i; rfl

theorem homR_r (i : Place n) (x : C.X i.p) (y : D.X (i.q+1)) :
    homR C D n (pure C D i.r x y) = twist i.p (pure C D i x (liftD D i.q y)) := by
  rw [homR,lift_pure]
  suffices ∀ q : ℤ, ∀ h : q+1=i.q+1, ∀ e : i.p+q=n,
      pure C D ⟨i.p,q,e⟩ x (twist i.p (down D q (i.q+1) h) y) =
        twist i.p (pure C D i x (liftD D i.q y)) from
    this (i.q+1-1) (by omega) (by have := i.sum;omega)
  intro q h e
  obtain rfl : q=i.q := by omega
  cases i
  unfold twist
  split
  · rfl
  · exact map_neg _ _

#print axioms homL_l
#print axioms homR_r
end
end HigherReconstruction.DiagonalTensor
