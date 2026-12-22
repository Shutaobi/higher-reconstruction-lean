import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalCohomology

/-!
The actual rank-one trivial matrix factorization in the literal
parity-matrix model. The odd-to-even entry is f, the even-to-odd
entry is 1, and the specified degree -1 endomorphism is the
opposite matrix unit with coefficient 1.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open scoped BigOperators
open DiagonalClasses (cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]

def freeLineShape31 : Shape where
  idx := Bool
  w i := if i then 1 else 0

def freeLineMatrix31 (f : A) : Matrix Bool Bool A :=
  fun i j => if i then (if j then 0 else 1) else (if j then f else 0)

def freeLineHomotopyMatrix31 : Matrix Bool Bool A :=
  fun i j => if i then 0 else (if j then 1 else 0)

def freeLineFactor31 (f : A) : Factor A f where
  size := freeLineShape31
  D := freeLineMatrix31 f
  odd := by
    apply (Shape.parity freeLineShape31 freeLineShape31 A (freeLineMatrix31 f) 1).mpr
    intro i j hij
    cases i <;> cases j <;> norm_num [freeLineShape31, freeLineMatrix31] at hij ⊢
  square := by
    ext i j
    change Bool at i j
    cases i <;> cases j <;>
      simp [freeLineShape31, freeLineMatrix31, Matrix.mul_apply, Fintype.sum_bool,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem freeLineHomotopyMatrix_identity31 (f : A) :
    freeLineMatrix31 f * freeLineHomotopyMatrix31 +
      freeLineHomotopyMatrix31 * freeLineMatrix31 f = (1 : Matrix Bool Bool A) := by
  ext i j
  cases i <;> cases j <;>
    simp [freeLineMatrix31, freeLineHomotopyMatrix31, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply]

abbrev freeLineLabel31 (f : A) : Label f := ULift.up (freeLineFactor31 f)
variable (φ : k →+* A) (f : A)
private abbrev freeLineTable31 := (literal φ f).dg
local notation "L" => freeLineTable31 φ f
local notation "Q₀" => freeLineLabel31 f

def freeLineLiteralHomotopy31 : ((L).hom Q₀ Q₀).X (-1) := by
  change ↥(freeLineShape31.entries freeLineShape31 A (-1))
  refine ⟨freeLineHomotopyMatrix31, ?_⟩
  apply (Shape.parity freeLineShape31 freeLineShape31 A freeLineHomotopyMatrix31 (-1)).mpr
  intro i j hij
  cases i <;> cases j <;> norm_num [freeLineShape31, freeLineHomotopyMatrix31] at hij ⊢

theorem freeLineLiteralHomotopy_d31 :
    ((L).hom Q₀ Q₀).d (-1) (freeLineLiteralHomotopy31 φ f) = (L).id Q₀ := by
  apply Subtype.ext
  change raw φ (q:=Q₀) (r:=Q₀) (n:=0)
      (((L).hom Q₀ Q₀).d (-1) (freeLineLiteralHomotopy31 φ f)) = raw φ ((L).id Q₀)
  letI : DecidableEq (freeLineLabel31 f).down.size.idx := inferInstanceAs (DecidableEq Bool)
  rw [entry_d, entry_id]
  change freeLineMatrix31 f * freeLineHomotopyMatrix31 -
      -(freeLineHomotopyMatrix31 * freeLineMatrix31 f) = 1
  rw [sub_neg_eq_add]
  exact freeLineHomotopyMatrix_identity31 f

theorem freeLineLiteral_ident_zero31 : (L).ident Q₀ = 0 := by
  let W := (L).hom Q₀ Q₀
  let z : cycles W 0 := ⟨(L).id Q₀,(L).closed Q₀⟩
  change cls W 0 z = 0
  apply (Submodule.Quotient.mk_eq_zero (exacts W 0)).mpr
  let y : W.X ((-1:ℤ)+1) := (L).id Q₀
  change y ∈ DiagonalEnriched.boundaries W ((-1:ℤ)+1)
  exact (DiagonalEnriched.boundary_at (D:=W) (n:=(-1:ℤ)) y).mpr
    ⟨freeLineLiteralHomotopy31 φ f, freeLineLiteralHomotopy_d31 φ f⟩

#print axioms freeLineFactor31
#print axioms freeLineHomotopyMatrix_identity31
#print axioms freeLineLiteralHomotopy_d31
#print axioms freeLineLiteral_ident_zero31
end HigherReconstruction.PointRecovery.Morita.Z2
end
