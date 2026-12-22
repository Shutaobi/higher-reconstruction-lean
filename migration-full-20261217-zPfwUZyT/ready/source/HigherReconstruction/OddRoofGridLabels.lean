import HigherReconstruction.OddRoofGridStencil
/-! Reorder the finite monomial quadrature and the finite labelled
graph list, before applying the lifted charge. No uniqueness of the
graph labels and no analytic limit interchange is needed. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

open Edge
open Edge.Geometry (sourceKey)
open Graph.Angular (Mon Term specialize)
variable {K : Type*} [Field K] [CharZero k] {G : Geometry K k}
variable {R : Table P} {m n : ℕ}

variable (f : MvPowerSeries I k) {s₀ : Finset (Key I)}

theorem quad_stencil (n : ℕ) (U : List (Term K P)) (v : List P.S)
    (h : ∀ t ∈ U, ∀ j ∈ t.labels.map sourceKey, j ∈ s₀) :
    quad s₀ (Weight.source f) (n+1) (stencil U v) = valued f n U v := by
  induction U with
  | nil =>
    change quad s₀ (Weight.source f) (n+1) (0 : List (Key I) → Letters k P.S) = 0
    rw [map_zero]
  | cons t U ih =>
    rw [stencil_cons,map_add,quad_delta _ _ _ _ (h t List.mem_cons_self),
      read_term,valued_cons,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem quad_lift (n : ℕ) (G : Geometry K k) (w : List (E P)) (hn : 1 ≤ n)
    (h : ∀ t ∈ (G.family P).rows (w.map Prod.fst).length,
      ∀ j ∈ t.labels.map sourceKey, j ∈ s₀) :
    quad s₀ (Weight.source f) (n+1) (fun js =>
      lift false P.g P.g 1 (fun v => Graph.correction (G.pureTerms P js v.length) v) w) =
    angularRow P ((G.family P).actual f) n w := by
  simp only [angularRow,lift,Unfold.even_sign,one_smul]
  let v := w.map Prod.fst
  let D := G.family P
  let M : Letters k P.S →ₗ[k] Letters k (E P) :=
    Unfold.move false P.g (degree (Unfold.wt false P.g) w + 1)
  change quad s₀ (Weight.source f) (n+1) (fun js => M (stencil (D.rows v.length) v js)) =
    M (Graph.correction (select P n ((D.actual f).terms v.length)) v)
  rw [quad_map,quad_stencil f n _ _ h,select,Geometry.actual_raw D f v n hn]
  rfl

theorem Pure.higher (h : Pure W R G) (hw : 1 < W) (g : Certified W R)
    (hW : 3 < W) (hn : 1 ≤ n) :
    (series hw g).pointRow (Weight.source f) n = angularRow P ((G.family P).actual f) n := by
  funext w
  obtain ⟨m,hm,hall⟩ := all_terms hW hw (cutoff I W 1 w.length)
    ((G.family P).rows (w.map Prod.fst).length)
  rw [Series.pointRow,Pi.smul_apply,h.quad_row hw g f (by omega) w hm,
    inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1))]
  exact quad_lift f n G w hn hall

#print axioms quad_stencil
#print axioms quad_lift
#print axioms Pure.higher
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
