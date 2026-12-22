import HigherReconstruction.PaperJoins.Sec025COSOrdinaryMuActualObjectDegreeChains

/-! Target-side object/degree coordinates on the actual dg category.
The graded-slot equivalence below does NOT give its target a zero
differential: the differential statement reads the given dg differential
using the unary operation of this very grid. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
variable {k O : Type} [Field k] {C : Category.{0,0,1} k} {X : O → C.Obj}

def actualGridIndexToHomSlot21 (D : Grid C X) (i j : O) (n : ℤ) :
    D.index i j n ≃ PhysicalSourceSlot21 D.inc D.g i j n := by
  let f : D.index i j n → PhysicalSourceSlot21 D.inc D.g i j n :=
    fun t => ⟨⟨D.addr i j n t,rfl,rfl⟩,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y e
    exact (D.addr i j n).injective
      (congrArg (fun z : PhysicalSourceSlot21 D.inc D.g i j n => z.val.val) e)
  · rintro ⟨⟨⟨⟨a,b,p⟩,t⟩,hab⟩,hp⟩
    change a = i ∧ b = j at hab
    change p - 1 = n - 1 at hp
    obtain ⟨ha,hb⟩ := hab
    have hd : p = n := by omega
    subst a
    subst b
    subst p
    exact ⟨t,rfl⟩

def actualGridCellSlotCoordinates21 (D : Grid C X) (i j : O) (n : ℤ) :
    cell C X i j n ≃ₗ[k] (PhysicalSourceSlot21 D.inc D.g i j n →₀ k) :=
  (D.basis i j n).repr.trans
    (Finsupp.mapDomain.linearEquiv k k (actualGridIndexToHomSlot21 D i j n))

/-- A coefficient in the genuine target cell, not a newly chosen basis
or a formal graded list. The true cochain has the original put-coordinate. -/
theorem actualGridCellSlotCoordinates_read21 (D : Grid C X) (i j : O) (n : ℤ)
    (x : cell C X i j n) (t : D.index i j n) :
    actualGridCellSlotCoordinates21 D i j n x (actualGridIndexToHomSlot21 D i j n t) =
      D.put i j n x (D.addr i j n t) := by
  let e := actualGridIndexToHomSlot21 D i j n
  change Finsupp.mapDomain e ((D.basis i j n).repr x) (e t) =
    Finsupp.mapDomain (D.addr i j n) ((D.basis i j n).repr x) (D.addr i j n t)
  rw [Finsupp.mapDomain_apply e.injective,Finsupp.mapDomain_apply (D.addr i j n).injective]

theorem actualGridCellSlotCoordinates_differential21 (D : Grid C X) (i j : O) (n : ℤ)
    (x : cell C X i j n) (t : D.index i j (n+1)) :
    actualGridCellSlotCoordinates21 D i j (n+1) ((C.dg.hom (X j) (X i)).d n x)
      (actualGridIndexToHomSlot21 D i j (n+1) t) =
      unary D.raw (D.put i j n x) (D.addr i j (n+1) t) := by
  rw [actualGridCellSlotCoordinates_read21,D.differential]

/-- Genuine tensors in the *target* of the external A-infinity functor:
one actual cell from its cochain dg category per slot (nonzero d allowed).
There is no empty tensor factor, including for one-letter shapes. -/
def actualOriginalGridCellTensor21 (C : Category.{0,0,1} k) (X : O → C.Obj) :
    O → O → ℤ → List (O × ℤ) → ModuleCat.{0} k
  | i,j,p,[] => ModuleCat.of k (cell C X i j p)
  | i,j,p,(t,q)::s => ModuleCat.of k
      (cell C X i j p ⊗[k] (actualOriginalGridCellTensor21 C X j t q s : Type))

def actualGridCellsToOriginalTensor21 (D : Grid C X) : (i j : O) → (p : ℤ) → (s : List (O × ℤ)) →
    (actualOriginalGridCellTensor21 C X i j p s : Type) ≃ₗ[k]
      (physicalSourceTensor21 k D.inc D.g i j p s : Type)
  | i,j,p,[] => (actualGridCellSlotCoordinates21 D i j p).trans
      (originalCOSHomCoordinates21 k D.inc D.g i j p).symm
  | i,j,p,(t,q)::s => TensorProduct.congr
      ((actualGridCellSlotCoordinates21 D i j p).trans (originalCOSHomCoordinates21 k D.inc D.g i j p).symm)
      (actualGridCellsToOriginalTensor21 D j t q s)

#print axioms actualGridIndexToHomSlot21
#print axioms actualGridCellSlotCoordinates_differential21
#print axioms actualGridCellsToOriginalTensor21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
