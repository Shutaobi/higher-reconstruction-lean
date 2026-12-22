import HigherReconstruction.HHAngularCFEmitAll
/-! The period in the read-off is the one forced by the actual
shifted integer grade. No restriction on individual Laurent charges. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

variable [LinearOrder K]


theorem cubic_index (js : List (Key I)) (u : Program.Cubic js) :
    Geometry.index js = 1 + step false * CubicSector.extra js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have e := (u j List.mem_cons_self).1
    have t := ih (fun a ha => u a (List.mem_cons_of_mem _ ha))
    simp only [Geometry.index,step,CubicSector.extra,List.map_cons,List.sum_cons,
      Weight.deg,e,card_empty,Nat.cast_zero] at t ⊢
    omega

variable (P : Palette k I) (A : Star.Analytic K k) (o : Weight.Labels I)
    (js : List (Key I)) (w : List (E P))

def groundRead (μ : Volumes K k) : Letters k (E P) :=
  move false P.g (degree (wt false P.g) w + Geometry.index js)
    (emission P μ (js.map CubicSector.neutral) (w.map Prod.fst) w.length)

theorem emitted :
    (selected A o P).geometry.pureRow P js w =
      move false P.g (degree (wt false P.g) w + 1)
        (emission P A.volumes js (w.map Prod.fst) w.length) := by
  rw [pureRow,Pi.smul_apply,Unfold.lift,Unfold.even_sign,one_smul,← map_smul,List.length_map,
    emit_all]

theorem read_ground (u : Program.Cubic js) :
    (selected A o P).program.higher o js w =
      groundRead P js w A.volumes := by
  rw [Program.higher,if_pos u,CubicSector.shifted,emitted,← shift_move,
    groundRead,cubic_index js u,add_assoc]

theorem pure_selected (u : Program.Cubic js) (e : 2 ≤ js.length) :
    (selected A o P).program.table o js w =
      groundRead P js w A.volumes := by
  cases js with
  | nil => simp at e
  | cons j js =>
    cases js with
    | nil => simp at e
    | cons i l => exact read_ground P A o _ w u

#print axioms cubic_index
#print axioms emitted
#print axioms read_ground
#print axioms pure_selected
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
