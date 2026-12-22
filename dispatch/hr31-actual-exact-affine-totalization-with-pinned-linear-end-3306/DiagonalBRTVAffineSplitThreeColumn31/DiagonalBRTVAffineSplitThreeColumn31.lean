import HigherReconstruction.DiagonalBRTVThreeColumnCurvedContraction31
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod

/-! On the actual three columns of a degreewise split exact triple,
the signed vertical maps preserve columns and the row homotopy lowers
them. The explicit sum differential with scalar curvature is contracted
by the three-column polynomial, not by forgetting curvature. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u v
variable {R : Type u} [CommRing R] {A B C : Type v}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

def epRaiseColumns31 (i : A →ₗ[R] B) (p : B →ₗ[R] C) :
    Module.End R (A × B × C) where
  toFun x := (0,i x.1,p x.2.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def epLowerColumns31 (r : B →ₗ[R] A) (j : C →ₗ[R] B) :
    Module.End R (A × B × C) where
  toFun x := (r x.2.1,j x.2.2,0)
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

def epDiagonalColumns31 (u : Module.End R A) (v : Module.End R B) (w : Module.End R C) :
    Module.End R (A × B × C) where
  toFun x := (u x.1,v x.2.1,w x.2.2)
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

theorem epLowerColumns_cube31 (r : B →ₗ[R] A) (j : C →ₗ[R] B) :
    (epLowerColumns31 r j)^3 = 0 := by
  rw [show (3:ℕ) = 2+1 from rfl, pow_succ, pow_two]
  apply LinearMap.ext
  intro x
  change (r (j (0:C)),j (0:C),(0:C)) = (0,0,0)
  rw [map_zero j,map_zero r]

theorem epSplitRow_contraction31 (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (r : B →ₗ[R] A) (j : C →ₗ[R] B)
    (hA : r.comp i = LinearMap.id) (hB : i.comp r + j.comp p = LinearMap.id)
    (hC : p.comp j = LinearMap.id) :
    epRaiseColumns31 i p * epLowerColumns31 r j +
      epLowerColumns31 r j * epRaiseColumns31 i p = 1 := by
  apply LinearMap.ext
  intro x
  change (0+r (i x.1),i (r x.2.1)+j (p x.2.1),p (j x.2.2)+0) = x
  exact Prod.ext ((zero_add _).trans (LinearMap.congr_fun hA x.1))
    (Prod.ext (LinearMap.congr_fun hB x.2.1) ((add_zero _).trans (LinearMap.congr_fun hC x.2.2)))

theorem epDiagLower_eq31 (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (r : B →ₗ[R] A) (j : C →ₗ[R] B) :
    epDiagonalColumns31 u v w * epLowerColumns31 r j +
      epLowerColumns31 r j * epDiagonalColumns31 u v w =
    epLowerColumns31 (u.comp r + r.comp v) (v.comp j + j.comp w) := by
  apply LinearMap.ext
  intro x
  change (u (r x.2.1)+r (v x.2.1), v (j x.2.2)+j (w x.2.2), w 0+0) =
    (u (r x.2.1)+r (v x.2.1), v (j x.2.2)+j (w x.2.2), 0)
  rw [map_zero w,add_zero]

theorem epAffineSplitThreeColumn_contracts31 (f : R) (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (r : B →ₗ[R] A) (j : C →ₗ[R] B)
    (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (hA : r.comp i = LinearMap.id) (hB : i.comp r + j.comp p = LinearMap.id)
    (hC : p.comp j = LinearMap.id)
    (hcurv : let D := epRaiseColumns31 i p + epDiagonalColumns31 u v w
             D*D = f • 1) :
    let D := epRaiseColumns31 i p + epDiagonalColumns31 u v w
    ∃ H : Module.End R (A × B × C), D*H + H*D = 1 := by
  let row := epRaiseColumns31 i p
  let vert := epDiagonalColumns31 u v w
  let h := epLowerColumns31 r j
  let D := row + vert
  have hrow : row*h+h*row = 1 := epSplitRow_contraction31 i p r j hA hB hC
  have hcent : D*D*h = h*(D*D) := by
    have hD : D*D = f • 1 := hcurv
    rw [hD]
    apply LinearMap.ext
    intro x
    change f • h x = h (f • x)
    exact (map_smul h f x).symm
  have hdef : D*h+h*D-1 = epLowerColumns31 (u.comp r + r.comp v) (v.comp j + j.comp w) := by
    calc
      _ = (row*h+h*row) + (vert*h+h*vert) - 1 := by dsimp only [D]; noncomm_ring
      _ = vert*h+h*vert := by rw [hrow]; noncomm_ring
      _ = _ := epDiagLower_eq31 u v w r j
  have hn : (D*h+h*D-1)^3 = 0 := by
    rw [hdef]
    exact epLowerColumns_cube31 (u.comp r + r.comp v) (v.comp j + j.comp w)
  exact ⟨threeColumnCorrectedContraction31 D h, threeColumnCorrectedContraction_eq31 D h hcent hn⟩

#print axioms epLowerColumns_cube31
#print axioms epSplitRow_contraction31
#print axioms epDiagLower_eq31
#print axioms epAffineSplitThreeColumn_contracts31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
