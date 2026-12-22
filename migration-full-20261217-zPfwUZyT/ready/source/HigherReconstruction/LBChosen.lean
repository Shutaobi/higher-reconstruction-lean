import HigherReconstruction.LBLocal

/-! The middle letters are coordinates on the actual dg algebra; the
common quotient is that of its actual homogeneous cycles. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells
universe u
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4200
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X} {p : Zigzag X.val Y.val}
variable {Q R : Frame X} {U V : Frame Y}

open HHBarMap.DGSide
namespace Local
abbrev Cy (X : Live k) (n : ℤ) := At.cycles X.val.W X.val.d n
abbrev Total (X : Live k) := Π₀ n : ℤ, Cy X n

def quotient (X : Live k) : Total X →ₗ[k] (Π₀ n : ℤ, COS.H X.val n) :=
  DFinsupp.mapRange.linearMap (fun n => (At.boundaries X.val.W X.val.d n).mkQ)

theorem quotient_single (n : ℤ) (z : Cy X n) :
    quotient X (DFinsupp.single n z) =
      DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z) := by
  apply DFinsupp.ext
  intro j
  change (At.boundaries X.val.W X.val.d j).mkQ ((DFinsupp.single n z : Total X) j) = _
  by_cases h : j = n
  · subst j
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,map_zero]

variable {A : Type u} (e : Letters k A ≃ₗ[k] X.val.T)

def incl : Total X →ₗ[k] Letters k A :=
  e.symm.toLinearMap.comp (DFinsupp.lsum k (fun n => (Cy X n).subtype))

theorem incl_single (n : ℤ) (z : Cy X n) :
    incl e (DFinsupp.single n z) = e.symm z.val := by
  rw [incl,LinearMap.comp_apply,DFinsupp.lsum_single]
  rfl

theorem on_inputs (down : List A → Letters k R.I)
    (read : ∀ n (z : Cy X n), unary down (e.symm z.val) =
      R.mark.symm (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z))) :
    (unary down).comp (incl e) = R.mark.symm.toLinearMap.comp (quotient X) := by
  apply DFinsupp.lhom_ext
  intro n z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,quotient_single,incl_single]
  exact read n z

variable (s : ∀ n : ℤ, COS.H X.val n →ₗ[k] Cy X n)

def lift (Q : Frame X) : Letters k Q.I →ₗ[k] Total X :=
  (DFinsupp.mapRange.linearMap s).comp Q.mark.toLinearMap

theorem lift_class (Q : Frame X)
    (mark : ∀ n x, (At.boundaries X.val.W X.val.d n).mkQ (s n x) = x) :
    (quotient X).comp (lift s Q) = Q.mark.toLinearMap := by
  apply LinearMap.ext
  intro v
  apply DFinsupp.ext
  intro n
  exact mark n (Q.mark v n)

#print axioms Cy
#print axioms Total
#print axioms quotient
#print axioms quotient_single
#print axioms incl
#print axioms incl_single
#print axioms on_inputs
#print axioms lift
#print axioms lift_class
end Local
end HigherReconstruction.HHPrimitive.Anchor
end
