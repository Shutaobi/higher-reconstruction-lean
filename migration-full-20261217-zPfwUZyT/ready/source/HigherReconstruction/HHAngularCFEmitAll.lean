import HigherReconstruction.HHAngularCFEmit
/-! Identification of the unspecialized coefficient output on all
input words. The factorial is cancelled per source tuple. -/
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

variable (P : Palette k I) (μ : Volumes K k) (js : List (Key I)) (w : List P.S)

theorem read_batch (rows : List (Row K P)) :
    (js.length.factorial:k) • Graph.correction
      ((rows.filter (fun t => t.labels.map sourceKey == js)).map
        (fun t => t.graph.asTerm)) w =
      (rows.map (observe P js w)).sum := by
  induction rows with
  | nil => simp [Graph.correction]
  | cons a l ih =>
    by_cases e : a.labels.map sourceKey = js
    · simp only [Graph.correction,List.map_map] at ih
      simp only [List.filter_cons,beq_iff_eq.mpr e,↓reduceIte,List.map_cons,
        Graph.correction,List.sum_cons,smul_add,List.map_map,ih]
      rw [observe,if_pos e]
    have z : (a.labels.map sourceKey == js) = false := beq_eq_false_iff_ne.mpr e
    rw [List.filter_cons,z,if_neg (by decide : ¬ false = true),ih,List.map_cons,List.sum_cons,observe,if_neg e,zero_add]

def piece (D : Ground k m) : Letters k P.S :=
  ∑ a : Tickets I D, if marks D a = js then emit P D μ a w else 0

theorem one_piece (D : Ground k m) (u : D.orientation = divide k D.frame) :
    (((D.template μ).list P).map (observe P js w)).sum =
      piece P μ js w D := by
  rw [Template.list,List.map_map,Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  exact fun a _ => ticket_exact P D μ a w u js

theorem batch (D : List (Ground k m)) (u : ∀ t ∈ D,t.orientation = divide k t.frame) :
    (((D.map (fun t => t.template μ)).flatMap (fun t => t.list P)).map
      (observe P js w)).sum =
      (D.map (piece P μ js w)).sum := by
  induction D with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,one_piece P μ js w a (u a List.mem_cons_self),
      ih (fun t ht => u t (List.mem_cons_of_mem a ht))]

def emission (m : ℕ) : Letters k P.S :=
  ∑ s : Admissible m, piece P μ js w (item k s)

theorem emit_all (A : Star.Analytic K k) (o : Weight.Labels I) (m : ℕ) :
    (js.length.factorial:k) • Graph.correction
      ((selected A o P).geometry.pureTerms P js m) w = emission P A.volumes js w m := by
  rw [pureTerms,read_batch]
  change ((((catalogue k m).map (fun t => t.template A.volumes)).flatMap
    (fun t => t.list P)).map (observe P js w)).sum = _
  rw [batch P A.volumes js w _ (fun t ht => (listed t ht).2),catalogue,
    List.map_map,Finset.sum_map_toList]
  rfl

#print axioms read_batch
#print axioms one_piece
#print axioms batch
#print axioms emit_all
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
