import HigherReconstruction.HHBarCharEvolution

/-! A derivation gives a formal algebra homomorphism from its initial section.
It is an automorphism if the velocity in direction j is one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Flow
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalShiftDerivatives

variable {k I : Type*} [Field k] [CharZero k] [DecidableEq I] (j : I)
local notation "dx" => coordDeriv (R:=k) j

variable (D : Derivation k (MvPowerSeries I k) (MvPowerSeries I k))

abbrev flow : (MvPowerSeries I k) → (MvPowerSeries I k) := evolve j (fun x => D x)

theorem flow_add (f g : (MvPowerSeries I k)) : flow j D (f+g) = flow j D f + flow j D g := by
  refine unique j (fun p : (MvPowerSeries I k) × (MvPowerSeries I k) => flow j D (p.1+p.2))
    (fun p => flow j D p.1 + flow j D p.2) ?_ ?_ (f,g)
  · intro p
    simp only [flow,erase_evolve,map_add]
  · intro m h p
    simp only [flow,derivative_evolve,map_add]
    simpa only [flow,map_add] using h (D p.1, D p.2)

theorem flow_mul (f g : (MvPowerSeries I k)) : flow j D (f*g) = flow j D f * flow j D g := by
  refine unique j (fun p : (MvPowerSeries I k) × (MvPowerSeries I k) => flow j D (p.1*p.2))
    (fun p => flow j D p.1 * flow j D p.2) ?_ ?_ (f,g)
  · intro p
    simp only [flow,erase_evolve,map_mul]
  · intro m h p
    dsimp only
    rw [show dx (flow j D (p.1 * p.2)) = flow j D (D (p.1 * p.2)) from
       derivative_evolve j (fun x => D x) _, D.leibniz, smul_eq_mul, smul_eq_mul,
       flow_add, map_add, (dx).leibniz, smul_eq_mul, smul_eq_mul, map_add,
       show dx (flow j D p.1) = flow j D (D p.1) from derivative_evolve j (fun x => D x) _,
       show dx (flow j D p.2) = flow j D (D p.2) from derivative_evolve j (fun x => D x) _]
    exact congrArg₂ (· + ·) (h (p.1, D p.2)) (h (p.2, D p.1))

theorem flow_zero : flow j D 0 = 0 :=
  add_left_cancel (a:=flow j D 0) (by rw [← flow_add, add_zero, add_zero])

theorem flow_closed (f : (MvPowerSeries I k)) (h : D f = 0) : flow j D f = erase {j} f := by
  refine unique j (fun _ : Unit => flow j D f) (fun _ => erase {j} f) ?_ ?_ ()
  · intro u
    rw [flow, erase_evolve, erase_twice]
  · intro m _ u
    rw [flow,derivative_evolve,h,derivative_erase]
    exact congrArg (coeff m) (flow_zero j D)

theorem flow_C (r : k) : flow j D (C r) = C r := by
  rw [flow_closed j D _ (by rw [c_eq_algebraMap,D.map_algebraMap]),erase_C]

def hom : (MvPowerSeries I k) →ₐ[k] (MvPowerSeries I k) where
  toFun := flow j D
  map_add' := flow_add j D
  map_mul' := flow_mul j D
  map_zero' := flow_zero j D
  map_one' := by simpa using flow_C j D 1
  commutes' := by intro r; rw [← c_eq_algebraMap]; exact flow_C j D r

theorem hom_erase (f : (MvPowerSeries I k)) : erase {j} (hom j D f) = erase {j} f :=
  erase_evolve j (fun x => D x) f

theorem hom_D (f : (MvPowerSeries I k)) : dx (hom j D f) = hom j D (D f) :=
  derivative_evolve j (fun x => D x) f

theorem hom_X (hj : D (X j) = 1) : hom j D (X j) = X j := by
  refine unique j (fun _ : Unit => hom j D (X j)) (fun _ => X j) ?_ ?_ ()
  · intro u
    exact hom_erase j D _
  · intro m _ u
    rw [hom_D,hj,map_one,coord_X,if_pos rfl]

#print axioms hom
#print axioms hom_X
end HigherReconstruction.Characteristic.Flow
