import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! Embed homological natural-number rows in the native integer slots:
degree -j-1 is the exact given row j+1. All transports are equality
of coherent modules, not shifts or a new homology model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]

structure ActualNativeNegativeNatRows31 (R : Type u) [CommRing R] where
  term : ℕ → Coh R
  d : ∀ j : ℕ, (term (j+1)).M →ₗ[R] (term j).M
  square : ∀ (j : ℕ) (x : (term (j+1+1)).M), d j (d (j+1) x) = 0

def actualNativeNegativeNatZero31 (R : Type u) [CommRing R] : Coh R where
  M := Fin 0 → R
  mod := inferInstance
  finite := Module.Finite.of_basis (Pi.basisFun R (Fin 0))

theorem actualNativeNegativeNatZero_subsingleton31 (R : Type u) [CommRing R] :
    Subsingleton (actualNativeNegativeNatZero31 R).M :=
  ⟨fun x y => funext (fun i => Fin.elim0 i)⟩

def actualNativeNegativeCohCast31 {A B : Coh R} (e : A = B) : A.M →ₗ[R] B.M := by
  cases e
  exact LinearMap.id

theorem actualNativeNegativeCohCast_injective31 {A B : Coh R} (e : A = B) :
    Function.Injective (actualNativeNegativeCohCast31 e) := by
  cases e
  intro x y h
  exact h

theorem actualNativeNegativeCohCast_loop31 {A B : Coh R} (e : A = B) (x : A.M) :
    actualNativeNegativeCohCast31 e.symm (actualNativeNegativeCohCast31 e x) = x := by
  cases e
  rfl

def actualNativeNegativeNatTerm31 (T : ActualNativeNegativeNatRows31 R) : ℤ → Coh R
  | .ofNat 0 => T.term 0
  | .ofNat (_+1) => actualNativeNegativeNatZero31 R
  | .negSucc j => T.term (j+1)

theorem actualNativeNegativeNat_index_succ31 (j : ℕ) :
    Int.negSucc (j+1) + 1 = Int.negSucc j := by omega

theorem actualNativeNegativeNatTerm_prev31 (T : ActualNativeNegativeNatRows31 R) (j : ℕ) :
    actualNativeNegativeNatTerm31 T (Int.negSucc j + 1) = T.term j := by
  cases j with
  | zero => rfl
  | succ j =>
      exact congrArg (actualNativeNegativeNatTerm31 T) (actualNativeNegativeNat_index_succ31 j)

def actualNativeNegativeNatD31 (T : ActualNativeNegativeNatRows31 R) (i : ℤ) :
    (actualNativeNegativeNatTerm31 T i).M →ₗ[R] (actualNativeNegativeNatTerm31 T (i+1)).M := by
  cases i with
  | ofNat _ => exact 0
  | negSucc j =>
      exact (actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 T j).symm).comp (T.d j)

theorem actualNativeNegativeNatD_nonnegative31 (T : ActualNativeNegativeNatRows31 R) (j : ℕ) :
    actualNativeNegativeNatD31 T (Int.ofNat j) = 0 := rfl

theorem actualNativeNegativeNatD_neg_apply31 (T : ActualNativeNegativeNatRows31 R)
    (j : ℕ) (x : (T.term (j+1)).M) :
    actualNativeNegativeNatD31 T (Int.negSucc j) x =
      actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 T j).symm (T.d j x) := rfl

theorem actualNativeNegativeNatD_cast31 (T : ActualNativeNegativeNatRows31 R)
    {i j : ℤ} (e : i = j) (x : (actualNativeNegativeNatTerm31 T i).M) :
    actualNativeNegativeNatD31 T j (actualNativeNegativeCohCast31
      (congrArg (actualNativeNegativeNatTerm31 T) e) x) =
      actualNativeNegativeCohCast31 (congrArg (fun u : ℤ => actualNativeNegativeNatTerm31 T (u+1)) e)
        (actualNativeNegativeNatD31 T i x) := by
  cases e
  rfl

#print axioms actualNativeNegativeNatTerm_prev31
#print axioms actualNativeNegativeNatD31
#print axioms actualNativeNegativeNatD_neg_apply31
#print axioms actualNativeNegativeNatD_cast31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
