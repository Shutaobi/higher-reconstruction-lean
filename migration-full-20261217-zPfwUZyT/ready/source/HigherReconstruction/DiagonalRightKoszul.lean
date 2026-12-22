import HigherReconstruction.DiagonalRightClosure
import HigherReconstruction.DiagonalTransportTower

/-!
# Compatibility of the right dg tensor with the coordinate model

Dropping all Koszul generators is natural on graded arrows even before
reduction, but not asserted to be a chain map at this stage.
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,w} Λ}
    {D E F : ModuleR Q}

variable (D : ModuleR Q)

def peel (X : Q.Obj) (n : ℤ) : (s : List Λ) →
    ((tensor D s).c X).X n →ₗ[Λ] (D.c X).X n
  | [] => LinearMap.id
  | _ :: s => (peel X n s).comp (LinearMap.fst _ _ _)

theorem peel_nat {X Y : Q.Obj} (s : List Λ)
    (n q t : ℤ) (h : n+q=t) (f : (Q.arrows X Y).X q) (x : ((tensor D s).c Y).X n) :
    peel D X t s ((tensor D s).act n q t h f x) =
      D.act n q t h f (peel D Y n s x) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih x.1

section Coordinates
open DiagonalPowerBoxes MvPowerSeries
universe u'
variable {A : Type u} {J : Type u'} [CommRing A] {P : Source.{max u u',v,w} (R A J)}
    (M : ModuleR P) (X₀ : P.Obj) (r : ℕ)

abbrev entries (A : Type u) [CommRing A] (r : ℕ) (s : List J) : List (R A J) :=
  s.map (fun i => X i ^ (r+1))

def adapter : (s : List J) → Chain ((tensor M (entries A r s)).c X₀)
    (koszul (M.c X₀) r s)
  | [] => Chain.id _
  | i :: s => DiagonalTriangle.liftCone (X i ^ (r+1)) (adapter s)

theorem adapter_iso (s : List J) (n : ℤ) :
    Function.Bijective ((adapter M X₀ r s).app n) := by
  induction s generalizing n with
  | nil => exact Function.bijective_id
  | cons i s ih => exact DiagonalTriangle.liftCone_bij _ _ ih _

theorem adapter_peel (s : List J) (n : ℤ) (x : ((tensor M (entries A r s)).c X₀).X n) :
    aug0 (M.c X₀) r n s ((adapter M X₀ r s).app n x) = peel M X₀ n (entries A r s) x := by
  induction s with
  | nil => rfl
  | cons i s ih => exact ih x.1

end Coordinates

#print axioms peel_nat
#print axioms adapter_iso
#print axioms adapter_peel
end
end HigherReconstruction.DiagonalRight
