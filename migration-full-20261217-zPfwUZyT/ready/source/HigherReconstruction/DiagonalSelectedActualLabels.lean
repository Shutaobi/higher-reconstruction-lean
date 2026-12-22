import HigherReconstruction.KOSelect
import HigherReconstruction.DiagonalSelectedIncidence
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open ContactDescent.Small.SelectedCells
open scoped Classical
universe u w z
variable {k : Type u} [Field k] {D : Category.{u,u,w} k} {E T : D.Obj} {O : Type z}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 5000

/-- The actual shifted objects in the selected finite model. The two
unshifted objects are the original generator and the regular object's
specified image, not replacements inferred from their ranks. -/
structure SelectedShifts (D : Category.{u,u,w} k) (E T : D.Obj) (O : Type z) where
  obj : O → D.Obj
  side : O → Bool
  shift : O → ℤ
  shifted : ∀ i, D.dg.GrSplit (obj i) (if side i then T else E) (shift i)
  originE : O
  originT : O
  atE : obj originE = E
  atT : obj originT = T

namespace SelectedShifts
variable (Z : SelectedShifts D E T O)
variable (hf : FourHom D E T)

include hf in
theorem size (i j : O) (n : ℤ) : FiniteDimensional k (D.dg.Hom (Z.obj i) (Z.obj j) n) := by
  have L (l : O) : (if Z.side l then T else E) = E ∨ (if Z.side l then T else E) = T := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact FourHom.shifted hf (L i) (L j) (Z.shifted i) (Z.shifted j) n

abbrev Label (Z : SelectedShifts D E T O) :=
  Σ p : O × O, Σ n : ℤ, Fin (Module.finrank k (D.dg.Hom (Z.obj p.1) (Z.obj p.2) n))

instance [Countable O] : Countable Z.Label :=
  inferInstanceAs (Countable (Σ p : O × O, Σ n : ℤ, Fin (Module.finrank k (D.dg.Hom (Z.obj p.1) (Z.obj p.2) n))))

def incidence : Incidence Z.Label O where
  source a := a.1.1
  target a := a.1.2

def degree (a : Z.Label) : ℤ := a.2.1 - 1

def selectedBasis (i j : O) (n : ℤ) :
    Module.Basis (Fin (Module.finrank k (D.dg.Hom (Z.obj i) (Z.obj j) n))) k (D.dg.Hom (Z.obj i) (Z.obj j) n) :=
  letI := Z.size hf i j n
  Module.finBasis k _

def blockLabels (i j : O) (n : ℤ) :
    {a : HomLabel Z.incidence i j // Z.degree a.val = n-1} ≃
      Fin (Module.finrank k (D.dg.Hom (Z.obj i) (Z.obj j) n)) where
  toFun := by
    rintro ⟨⟨⟨⟨x,y⟩,m,u⟩,e,f⟩,v⟩
    change x = i at e
    change y = j at f
    subst x
    subst y
    have H : m = n := by change m-1 = n-1 at v; omega
    subst m
    exact u
  invFun u := ⟨⟨⟨(i,j),n,u⟩,rfl,rfl⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟨x,y⟩,m,u⟩,e,f⟩,v⟩
    change x = i at e
    change y = j at f
    subst x
    subst y
    have H : m = n := by change m-1 = n-1 at v; omega
    subst m
    rfl
  right_inv := fun _ => rfl

def blockBasis (i j : O) (n : ℤ) :
    Module.Basis {a : HomLabel Z.incidence i j // Z.degree a.val = n-1} k (D.dg.Hom (Z.obj i) (Z.obj j) n) :=
  (Z.selectedBasis hf i j n).reindex (Z.blockLabels i j n).symm

#print axioms size
#print axioms selectedBasis
#print axioms blockLabels
#print axioms blockBasis
end SelectedShifts
end HigherReconstruction.PointRecovery.Morita
end
