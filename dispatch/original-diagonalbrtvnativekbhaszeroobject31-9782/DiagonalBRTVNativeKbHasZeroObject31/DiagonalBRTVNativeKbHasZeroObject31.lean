import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-! A genuine zero object of the original native K^b. Use the
bounded zero complex with an empty free coordinate block in every
degree, and the already checked literal zero maps. The universal
property is proved on representatives of the same homotopy quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u

private theorem actualNativeKbZeroTerm_subsingleton31 (R : Type u) :
    Subsingleton (Fin 0 → R) :=
  ⟨fun f g => funext (fun j => Fin.elim0 j)⟩

variable (R : Type u) [CommRing R]

def actualNativeKbZeroComplex31 : BoundedCoh R where
  cochain := {
    X := fun _ => Fin 0 → R
    d := fun _ => 0
    dd _ _ := rfl }
  finiteTerm _ :=
    @Module.Finite.pi R _ (Fin 0) (fun _ => R) _ _ _ (fun j => Fin.elim0 j)
  lower := 0
  upper := 0
  outside _ _ := actualNativeKbZeroTerm_subsingleton31 R

private theorem actualNativeKbZero_chainExt31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

private theorem actualNativeKbZero_from_chain31 {A : BoundedCoh R}
    (f : actualNativeKbZeroComplex31 R ⟶ A) :
    f = actualNativeConePredZeroChain31 (actualNativeKbZeroComplex31 R) A := by
  apply actualNativeKbZero_chainExt31
  intro i x
  letI : Subsingleton ((actualNativeKbZeroComplex31 R).cochain.X i) :=
    actualNativeKbZeroTerm_subsingleton31 R
  have hx : x = 0 := Subsingleton.elim _ _
  change f.app i x = 0
  rw [hx, map_zero]

private theorem actualNativeKbZero_to_chain31 {A : BoundedCoh R}
    (f : A ⟶ actualNativeKbZeroComplex31 R) :
    f = actualNativeConePredZeroChain31 A (actualNativeKbZeroComplex31 R) := by
  apply actualNativeKbZero_chainExt31
  intro i x
  letI : Subsingleton ((actualNativeKbZeroComplex31 R).cochain.X i) :=
    actualNativeKbZeroTerm_subsingleton31 R
  exact Subsingleton.elim _ _

def actualNativeKbZeroObject31 : Kbounded R :=
  (chainToKb R).obj (actualNativeKbZeroComplex31 R)

theorem actualNativeKbZero_isZero31 : Limits.IsZero (actualNativeKbZeroObject31 R) where
  unique_to W := by
    obtain ⟨A⟩ := W
    refine ⟨{
      default := (chainToKb R).map (actualNativeConePredZeroChain31 (actualNativeKbZeroComplex31 R) A)
      uniq := ?_ }⟩
    intro f
    obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective f
    exact congrArg (fun h : actualNativeKbZeroComplex31 R ⟶ A => (chainToKb R).map h)
      (actualNativeKbZero_from_chain31 R g)
  unique_from W := by
    obtain ⟨A⟩ := W
    refine ⟨{
      default := (chainToKb R).map (actualNativeConePredZeroChain31 A (actualNativeKbZeroComplex31 R))
      uniq := ?_ }⟩
    intro f
    obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective f
    exact congrArg (fun h : A ⟶ actualNativeKbZeroComplex31 R => (chainToKb R).map h)
      (actualNativeKbZero_to_chain31 R g)

def actualNativeKbHasZeroObject31 : Limits.HasZeroObject (Kbounded R) where
  zero := ⟨actualNativeKbZeroObject31 R, actualNativeKbZero_isZero31 R⟩

#print axioms actualNativeKbZeroComplex31
#print axioms actualNativeKbZero_isZero31
#print axioms actualNativeKbHasZeroObject31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
