import HigherReconstruction.DiagonalOrthogonalPresentation
import HigherReconstruction.DiagonalActionEvaluation

/-!
# Restrict the large probe category to any small test family

No size change is needed in the enriched Hom-complex. Only two
objects will be used: the generator and the source of comparison.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian DiagonalAction
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
namespace FiniteProbe
variable {I : Type} (B : I → Probe A p)

def family : Source.{u,u,0} A where
  Obj := I
  arrows i j := (source A p).arrows (B i) (B j)
  unit i := (source A p).unit (B i)
  mul {i j k} := (source A p).mul (X:=B i) (Y:=B j) (Z:=B k)

def cut (M : ModuleR (source A p)) : ModuleR (family B) where
  c i := M.c (B i)
  act {i j} := M.act (X:=B i) (Y:=B j)
  unital i := M.unital (B i)
  assoc {i j k} := M.assoc (X:=B i) (Y:=B j) (Z:=B k)
  leibniz {i j} := M.leibniz (X:=B i) (Y:=B j)

variable {M N : ModuleR (source A p)}

def cutNat (f : Natural M N) : Natural (cut B M) (cut B N) where
  atObj i := f.atObj (B i)
  natural {i j} := f.natural (X:=B i) (Y:=B j)

theorem cut_generated (g : Generated M N) : Generated (cut B M) (cut B N) := by
  induction g with
  | base => exact Generated.base
  | forward f hf _ ih => exact Generated.forward (cutNat B f) (fun i => hf (B i)) ih
  | back f hf _ ih => exact Generated.back (cutNat B f) (fun i => hf (B i)) ih
  | shift _ ih => exact Generated.shift ih
  | unshift _ ih => exact Generated.unshift ih
  | @sum J _ D _ ih => exact Generated.sum (B:=fun j => cut B (D j)) ih
  | cone f _ _ ih ik => exact Generated.cone (cutNat B f) ih ik
  | extension f _ _ ih ik => exact Generated.extension (cutNat B f) ih ik

abbrev obj (i : I) := cut B (rep (B i).obj)

theorem closed_identity (i : I) : ((obj B i).c i).d 0 ((family B).unit i) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change ((hom (B i).obj (B i).obj).d 0 ((source A p).unit (B i))).val x = 0
  rw [hom_apply]
  change (B i).obj.D x - twist 0 ((B i).obj.D x) = 0
  simp [twist]

#print axioms cut_generated
#print axioms closed_identity
end FiniteProbe
end
end HigherReconstruction.DiagonalEnriched
