import HigherReconstruction.HHAngularGraphPure
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
universe u v z z'
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
set_option maxHeartbeats 1250000
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace Edge
open Graph
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 140000
open Graph.Angular
open scoped Classical
variable {K : Type z} [Field K] {m : ℕ}
namespace Geometry
open HigherReconstruction.OddRoof.DiscChart
variable (G : Geometry K k) (P : Palette k I)
/-! Guard arithmetic for an ordered list of monomial vertices.
No terminal cutoff is imposed here. The total number of eta slots,
total number of outgoing θ flags and both coordinate changes are
separately visible. -/

variable {P}

def order (j : Weight.Key I) := Weight.arity j.s j.e.degree
def extChange (j : Weight.Key I) := Weight.exteriorChange j.s j.e.degree
def intChange (j : Weight.Key I) := Weight.deg j.s j.r + 1 - order j
def depth (W : ℕ) (js : List (Weight.Key I)) :=
  (js.map (fun j => Weight.weight W j.s j.r j.e.degree)).sum
def index (js : List (Weight.Key I)) :=
  (js.map (fun j => Weight.deg j.s j.r - 1)).sum + 1

theorem depth_formula (W : ℕ) (js : List (Weight.Key I)) :
    depth W js = -(W:ℤ) * (js.map intChange).sum + (js.map extChange).sum := by
  induction js with
  | nil => simp [depth]
  | cons j js ih =>
    unfold depth at ih ⊢
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    rw [Weight.convention]
    unfold intChange extChange order
    ring

theorem index_formula (js : List (Weight.Key I)) :
    index js = (js.map intChange).sum + (js.map order).sum - 2*js.length + 1 := by
  induction js with
  | nil => simp [index]
  | cons j js ih =>
    simp only [index,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at ih ⊢
    unfold intChange at *
    omega

theorem index_at (js : List (Weight.Key I)) (m : ℕ)
    (hv : (js.map order).sum = m + 2*(js.length:ℤ) - 2) :
    index js = (js.map intChange).sum + (m:ℤ) - 1 := by
  rw [index_formula]
  omega

theorem tail_by_change (W : ℕ) (js : List (Weight.Key I)) (f : Arrays P)
    (hn : Taylor.norm (P.u,0) f)
    (h : ∀ w, ∀ z ∈ (f w).support,
       (js.map order).sum = (w.length:ℤ) + 2*(js.length:ℤ) - 2 ∧
       changeInt P false w z = (js.map intChange).sum ∧
       changeExt P w z = (js.map extChange).sum) :
    f ∈ tail P .even (W:ℤ) (depth W js) (index js) := by
  apply (tail_iff P).mpr
  refine ⟨⟨hn,?_⟩,?_⟩
  · intro w z hz
    obtain ⟨a,b,_⟩ := h w z hz
    rw [index_at js w.length a]
    rw [changeInt,internal,sum_internal] at b
    omega
  · intro w z hz
    obtain ⟨_,a,b⟩ := h w z hz
    change depth W js ≤ weight P (W:ℤ) false w z
    rw [depth_formula,weight,a,b]

#print axioms depth_formula
#print axioms index_formula
#print axioms tail_by_change

theorem pure_axis (l : List (Mon I)) :
    ((l.map sourceKey).map order).sum = (((l.map (fun x => x.val.degree)).sum:ℕ):ℤ) ∧
    ((l.map sourceKey).map intChange).sum =
      2*(l.length:ℤ) - ((l.map sourceKey).map order).sum ∧
    ((l.map sourceKey).map extChange).sum = -((l.map sourceKey).map order).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have x : order (sourceKey a) = (a.val.degree:ℤ) := by
      simp [order,sourceKey,Weight.arity,Weight.eta]
    have y : intChange (sourceKey a) = 2 - (a.val.degree:ℤ) := by
      rw [intChange,x]
      simp [Weight.deg,sourceKey]
    have z : extChange (sourceKey a) = -(a.val.degree:ℤ) := by
      simp [extChange,Weight.exteriorChange,Weight.theta,Weight.eta,sourceKey]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add,x,y,z]
    omega

theorem exterior_sum (P : Palette k I) (w : List (E P)) :
    degree (exterior P) w = origin P.g w + w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_succ]
    change exterior P a + degree (exterior P) w =
      P.g a.1 + origin P.g w + ((w.length:ℤ)+1)
    rw [ih,Palette.g,exterior]
    omega

theorem pure_support {js : List (Weight.Key I)} {w : List (E P)} {z : E P}
    (hz : z ∈ (G.pureRow P js w).support) :
    (js.map order).sum = (w.length:ℤ) + 2*(js.length:ℤ)-2 ∧
    changeInt P false w z = (js.map intChange).sum ∧
    changeExt P w z = (js.map extChange).sum := by
  rw [pureRow_at] at hz
  have hs := Finsupp.support_smul hz
  rw [Unfold.lift,Unfold.even_sign,one_smul,Unfold.move,Finsupp.lmapDomain_apply] at hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  obtain ⟨J,hJ,ha⟩ := Graph.witness ha
  obtain ⟨t,ht,rfl,rfl⟩ := G.term_evidence _ _ J hJ
  have l := t.graph.shape.dimension
  rw [(G.family P).arity _ t ht,List.length_map] at l
  have p : t.graph.shape.valence.length = t.labels.length := by
    rw [← t.valence,List.length_map]
  have a₁ := (pure_axis t.labels).1
  rw [t.valence] at a₁
  have a₂ := (pure_axis t.labels).2
  have hz' : P.g a = origin P.g w + 1 - 2*(t.graph.shape.valence.length:ℤ) :=
    (t.graph.asTerm.support ha).2
  rw [List.length_map]
  refine ⟨by omega,?_,?_⟩
  · simp only [changeInt,sum_internal,internal,wt,step,degree_wt,Unfold.charge,hz']
    omega
  · rw [changeExt,exterior_sum]
    simp only [exterior]
    rw [Palette.g] at hz'
    omega

theorem pure_tail (W : ℕ) (js : List (Weight.Key I)) :
    G.pureRow P js ∈ tail P .even (W:ℤ) (depth W js) (index js) := by
  refine tail_by_change W js _ ?_ (fun _ _ h => G.pure_support h)
  intro w hu
  rw [pureRow_at,Unfold.lift,Graph.unit _ (List.mem_map_of_mem (f:=Prod.fst) hu),
    map_zero,smul_zero,smul_zero]

#print axioms pure_axis
#print axioms pure_support
#print axioms pure_tail
end Geometry
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
