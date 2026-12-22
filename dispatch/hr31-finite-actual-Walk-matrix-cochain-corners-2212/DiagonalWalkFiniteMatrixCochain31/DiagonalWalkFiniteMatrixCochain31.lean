import HigherReconstruction.DiagonalMoritaTable

/-! Degreewise matrices on a native dg category. Before finite
composition is imposed, the cochain complex and all literal entry
injections/projections are already determined. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (L : Table.{u,v,w} k S)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000

abbrev MatrixDegree31 (p : ℤ) := ∀ x y : S, (L.hom x y).X p

def matrixD31 (p : ℤ) : MatrixDegree31 L p →ₗ[k] MatrixDegree31 L (p+1) where
  toFun f := fun x y => (L.hom x y).d p (f x y)
  map_add' f g := by
    funext x y
    exact map_add ((L.hom x y).d p) (f x y) (g x y)
  map_smul' c f := by
    funext x y
    exact map_smul ((L.hom x y).d p) c (f x y)

def matrixComplex31 : Cochain.{u,max v w} k where
  X := MatrixDegree31 L
  d := matrixD31 L
  dd p f := by
    funext x y
    exact (L.hom x y).dd p (f x y)

def matrixRead31 (x y : S) (p : ℤ) : MatrixDegree31 L p →ₗ[k] (L.hom x y).X p where
  toFun f := f x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixRead31_d (x y : S) (p : ℤ) (f : MatrixDegree31 L p) :
    matrixRead31 L x y (p+1) (matrixD31 L p f) = (L.hom x y).d p (matrixRead31 L x y p f) := rfl

variable [DecidableEq S]

def matrixSlotCoeff31 {a b : S} {p : ℤ} (f : (L.hom a b).X p) (x y : S) : (L.hom x y).X p :=
  if hx : x=a then if hy : y=b then hx.symm ▸ (show (L.hom a y).X p from hy.symm ▸ f) else 0 else 0

def matrixSlot31 (a b : S) (p : ℤ) : (L.hom a b).X p →ₗ[k] MatrixDegree31 L p where
  toFun f := matrixSlotCoeff31 L f
  map_add' f g := by
    funext x y
    change matrixSlotCoeff31 L (f+g) x y = matrixSlotCoeff31 L f x y + matrixSlotCoeff31 L g x y
    by_cases hx : x=a
    · subst x
      by_cases hy : y=b
      · subst y; simp [matrixSlotCoeff31]
      · simp [matrixSlotCoeff31,hy]
    · simp [matrixSlotCoeff31,hx]
  map_smul' c f := by
    funext x y
    change matrixSlotCoeff31 L (c • f) x y = c • matrixSlotCoeff31 L f x y
    by_cases hx : x=a
    · subst x
      by_cases hy : y=b
      · subst y; simp [matrixSlotCoeff31]
      · simp [matrixSlotCoeff31,hy]
    · simp [matrixSlotCoeff31,hx]

theorem matrixSlot31_self (a b : S) (p : ℤ) (f : (L.hom a b).X p) :
    matrixSlot31 L a b p f a b = f := by
  change matrixSlotCoeff31 L f a b = f
  simp [matrixSlotCoeff31]

theorem matrixSlot31_elseLeft (a b x y : S) (p : ℤ) (f : (L.hom a b).X p) (h : x≠a) :
    matrixSlot31 L a b p f x y = 0 := by
  change matrixSlotCoeff31 L f x y = 0
  simp [matrixSlotCoeff31,h]

theorem matrixSlot31_elseRight (a b x y : S) (p : ℤ) (f : (L.hom a b).X p) (h : y≠b) :
    matrixSlot31 L a b p f x y = 0 := by
  change matrixSlotCoeff31 L f x y = 0
  by_cases hx : x=a <;> simp [matrixSlotCoeff31,hx,h]

theorem matrixSlot31_d (a b : S) (p : ℤ) (f : (L.hom a b).X p) :
    matrixD31 L p (matrixSlot31 L a b p f) = matrixSlot31 L a b (p+1) ((L.hom a b).d p f) := by
  funext x y
  change (L.hom x y).d p (matrixSlot31 L a b p f x y) = _
  by_cases hx : x=a
  · subst x
    by_cases hy : y=b
    · subst y; rw [matrixSlot31_self,matrixSlot31_self]
    · rw [matrixSlot31_elseRight L _ _ _ _ _ _ hy,map_zero,matrixSlot31_elseRight L _ _ _ _ _ _ hy]
  · rw [matrixSlot31_elseLeft L _ _ _ _ _ _ hx,map_zero,matrixSlot31_elseLeft L _ _ _ _ _ _ hx]

#print axioms matrixComplex31
#print axioms matrixRead31_d
#print axioms matrixSlot31_self
#print axioms matrixSlot31_elseLeft
#print axioms matrixSlot31_elseRight
#print axioms matrixSlot31_d
end HigherReconstruction.PointRecovery.Morita.Table
end
