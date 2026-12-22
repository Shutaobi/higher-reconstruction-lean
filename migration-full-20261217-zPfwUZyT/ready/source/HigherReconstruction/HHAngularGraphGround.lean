import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import HigherReconstruction.HHAngularAxisLaurent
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
/-! The quotient chart with b+1 (not b) aerial points: fix the
first point at (0,1) by translations and positive real dilations.
The remaining b aerial points have two coordinates each; each of
the m real points has one. No angular graph of positive Taylor order
is silently conflated with the order-zero multiplication. -/
abbrev Slot (b m : ℕ) := (Fin b × Bool) ⊕ Fin m
abbrev Vertex (b m : ℕ) := Fin (b+1) ⊕ Fin m
abbrev Chart (K : Type z) (b m : ℕ) := Slot b m → K

theorem dimension (b m : ℕ) :
    Fintype.card (Slot b m) = 2*(b+1)+m-2 := by
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def aerial (x : Chart K b m) : Fin (b+1) → K × K :=
  Fin.cases (0,1) (fun i => (x (.inl (i,false)), x (.inl (i,true))))

def point (x : Chart K b m) : Vertex b m → K × K :=
  Sum.elim (aerial x) (fun j => (x (.inr j),0))

def speed (h : Chart K b m) : Fin (b+1) → K × K :=
  Fin.cases (0,0) (fun i => (h (.inl (i,false)), h (.inl (i,true))))

def tangent (h : Chart K b m) : Vertex b m → K × K :=
  Sum.elim (speed h) (fun j => (h (.inr j),0))

def bar (z : K × K) : K × K := (z.1, -z.2)
def radius (z : K × K) : K := z.1*z.1 + z.2*z.2
def dArg (z v : K × K) : K := (z.1*v.2-z.2*v.1)/radius z

/-- d arg ((q−p)/(q−conj p)). The common (2π)⁻¹ is left
in the external integration/weight functional. -/
def form (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) : K :=
  dArg (point x t - aerial x i) (tangent h t - speed h i) -
    dArg (point x t - bar (aerial x i)) (tangent h t - bar (speed h i))

theorem speed_ground (j : Fin m) (i : Fin (b+1)) :
    speed (Pi.single (.inr j) (1:K)) i = 0 := by
  change _ = (0,0)
  cases i using Fin.cases
  · rfl
  · simp [speed]

theorem tangent_ground (j : Fin m) (t : Vertex b m) (miss : t ≠ .inr j) :
    tangent (Pi.single (.inr j) (1:K)) t = 0 := by
  cases t with
  | inl i => exact speed_ground j i
  | inr l =>
    have ne : l ≠ j := fun e => miss (congrArg Sum.inr e)
    change _ = (0,0)
    simp [tangent,Pi.single_apply,ne]

theorem form_ground (x : Chart K b m) (j : Fin m)
    (i : Fin (b+1)) (t : Vertex b m) (miss : t ≠ .inr j) :
    form x (Pi.single (.inr j) 1) i t = 0 := by
  rw [form,tangent_ground j t miss,speed_ground]
  simp [dArg,bar]

#print axioms dimension
#print axioms form_ground
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end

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
/-! Each edge contributes one ordered row. Admissibility includes
no loops and no multiple arrows with the same oriented endpoints.
Any orientation convention contributes only an overall scalar.
The chart is the open configuration domain, not its compactification. -/
structure Graph (b m : ℕ) where
  src : Slot b m → Fin (b+1)
  dst : Slot b m → Vertex b m
  proper : ∀ e, dst e ≠ .inl (src e)
  simple : Function.Injective (fun e => (src e,dst e))

namespace Graph
variable (G : Graph b m)

def valence (i : Fin (b+1)) : ℕ :=
  (Finset.univ.filter (fun e => G.src e = i)).card

theorem total :
    ∑ i, G.valence i = 2*(b+1)+m-2 := by
  unfold valence
  rw [Finset.sum_card_fiberwise_eq_card_filter,← dimension]
  simp

theorem arity :
    (m:ℤ) = (∑ i, (G.valence i:ℤ)) - 2*(b+1) + 2 := by
  have t := G.total
  rw [← Nat.cast_sum]
  omega

def rows (x : Chart K b m) : Matrix (Slot b m) (Slot b m) K :=
  Matrix.of (fun i j => form x (Pi.single j 1) (G.src i) (G.dst i))

theorem zero_column (x : Chart K b m) (j : Fin m)
    (miss : ∀ e, G.dst e ≠ .inr j) (e : Slot b m) :
    G.rows x e (.inr j) = 0 := form_ground x j _ _ (miss e)

theorem zero_det (x : Chart K b m) (j : Fin m)
    (miss : ∀ e, G.dst e ≠ .inr j) : (G.rows x).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero (.inr j) (G.zero_column x j miss)

end Graph

variable [LinearOrder K]

abbrev OpenChart (K : Type z) [Field K] [LinearOrder K] (b m : ℕ) :=
  {x : Chart K b m // (∀ i, 0 < (aerial x i).2) ∧
    Function.Injective (aerial x) ∧ StrictMono (fun j => x (.inr j))}

structure Measure (K : Type z) (k : Type) [Field K] [LinearOrder K] [Field k] (b m : ℕ) where
  integrate : (OpenChart K b m → K) → K
  zero : integrate 0 = 0
  scalar : K →+* k

namespace Measure

variable (μ : Measure K k b m)

def weight (G : Graph b m) : k :=
  μ.scalar (μ.integrate (fun x => (G.rows x.val).det))

theorem weight_zero (G : Graph b m) (j : Fin m)
    (h : ∀ e, G.dst e ≠ .inr j) : μ.weight G = 0 := by
  have e : (fun x : OpenChart K b m => (G.rows x.val).det) = 0 :=
    funext (fun x => G.zero_det x.val j h)
  rw [weight,e,μ.zero,map_zero]

end Measure

#print axioms Graph.arity
#print axioms Graph.zero_column
#print axioms Graph.zero_det
#print axioms Measure.weight_zero
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end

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
/-! Specialize the preceding mixed Laurent packet compiler.
Each incoming arrow really differentiates the target; scalar weights
are not counted as incidence. The exponent on ∂u is positive. -/
inductive Label (I : Type)
  | exterior (i : I)
  | ordinary
  | logarithmic

def Label.hit (k : Type) : Label I → Hit k I
  | .exterior i => .theta i
  | .ordinary => .partialU 1
  | .logarithmic => .logU

variable (P : Palette k I)

theorem euler_unit : euler P 1 = 0 := by
  rw [← P.evenFrame.one]
  change euler P (P.basic (P.u,0)) = 0
  rw [euler_basis,Int.cast_zero,zero_smul]

theorem label_unit (a : Label I) : (a.hit k).act P 1 = 0 := by
  cases a with
  | exterior i => exact D_one i
  | ordinary => rw [Label.hit,Hit.act,pow_one,du_apply,euler_unit,smul_zero]
  | logarithmic => exact euler_unit P

theorem incoming_zero (l : List (Hit k I)) :
    incoming P 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    change incoming P (o.act P 0) l = 0
    rw [map_zero,ih]

theorem incoming_unit (a : Slot b m → Label I) (l : List (Slot b m)) (h : l ≠ []) :
    incoming P 1 (l.map (fun e => (a e).hit k)) = 0 := by
  cases l with
  | nil => exact (h rfl).elim
  | cons e l =>
    change incoming P (((a e).hit k).act P 1) (l.map (fun t => (a t).hit k)) = 0
    rw [label_unit,incoming_zero]

structure Decorated (P : Palette k I) (b m : ℕ) extends Graph b m where
  label : Slot b m → Label I
  incomingOrder : Vertex b m → List (Slot b m)
  distinct : ∀ t, (incomingOrder t).Nodup
  incidence : ∀ t e, e ∈ incomingOrder t ↔ dst e = t
  order : List (Vertex b m)
  unique : order.Nodup
  complete : order.toFinset = Finset.univ
  prefactor : (Vertex b m → P.S) → k

namespace Decorated
variable {P} (G : Decorated P b m)

def flags (t : Vertex b m) := (G.incomingOrder t).map (fun e => (G.label e).hit k)

theorem hit_unit (j : Fin m) (e : Slot b m) (he : G.dst e = .inr j) :
    incoming P 1 (G.flags (.inr j)) = 0 := by
  apply incoming_unit P G.label
  exact List.ne_nil_of_mem ((G.incidence (.inr j) e).mpr he)

theorem hit_wedge (j : Fin m) (e : Slot b m) (he : G.dst e = .inr j)
    (x : Inputs (Vertex b m) k I) (hx : x (.inr j) = 1) :
    Laurent.wedge P G.flags G.order x = 0 := by
  apply List.prod_eq_zero
  have hj : (.inr j : Vertex b m) ∈ G.order := List.mem_toFinset.mp (by
    rw [G.complete]
    exact Finset.mem_univ _)
  exact List.mem_map.mpr ⟨.inr j,hj,by rw [hx,G.hit_unit j e he]⟩

end Decorated

#print axioms label_unit
#print axioms incoming_unit
#print axioms Decorated.hit_wedge
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end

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
variable [LinearOrder K] (μ : Measure K k b m) {P : Palette k I}

namespace Decorated
variable (G : Decorated P b m)

def packet : Packet P (Vertex b m) where
  flags := G.flags
  order := G.order
  unique := G.unique
  complete := G.complete
  signWeight v := μ.weight G.toGraph * G.prefactor v

theorem apply_unit (v : Vertex b m → P.S) (j : Fin m)
    (x : Inputs (Vertex b m) k I) (hx : x (.inr j) = 1) :
    (G.packet μ).apply P v x = 0 := by
  change (μ.weight G.toGraph * G.prefactor v) • Laurent.wedge P G.flags G.order x = 0
  by_cases h : ∃ e, G.dst e = .inr j
  · obtain ⟨e,he⟩ := h
    rw [G.hit_wedge j e he x hx,smul_zero]
  · rw [μ.weight_zero G.toGraph j (not_exists.mp h),zero_mul,zero_smul]

end Decorated

def evaluate (graphs : List (Decorated P b m)) (v : Vertex b m → P.S)
    (x : Inputs (Vertex b m) k I) :=
  combine P (graphs.map (fun G => G.packet μ)) v x

theorem normalized (graphs : List (Decorated P b m)) (v : Vertex b m → P.S)
    (j : Fin m) (x : Inputs (Vertex b m) k I) (hx : x (.inr j) = 1) :
    evaluate μ graphs v x = 0 := by
  induction graphs with
  | nil => rfl
  | cons G graphs ih =>
    change (G.packet μ).apply P v x + evaluate μ graphs v x = 0
    rw [G.apply_unit μ v j x hx,ih,add_zero]

theorem normalized_word (graphs : List (Decorated P b m))
    (w : Vertex b m → P.S × ℤ) (j : Fin m) (hj : w (.inr j) = (P.u,0)) :
    evaluate μ graphs (Prod.fst ∘ w) (P.basic ∘ w) = 0 := by
  apply normalized μ graphs _ j
  rw [Function.comp_apply,hj]
  exact P.evenFrame.one

theorem extend (l r : List (Decorated P b m))
    (polynomial : ∀ (v : Vertex b m → P.S) (z : Vertex b m → ℕ),
      evaluate μ l v (fun i => P.basic (v i,z i)) =
      evaluate μ r v (fun i => P.basic (v i,z i)))
    (w : Vertex b m → P.S × ℤ) :
    evaluate μ l (Prod.fst ∘ w) (P.basic ∘ w) =
    evaluate μ r (Prod.fst ∘ w) (P.basic ∘ w) :=
  by
    unfold evaluate at polynomial ⊢
    exact graph_extension P (b:=b+1) (m:=m)
      (l.map (fun G : Decorated P b m => G.packet μ))
      (r.map (fun G : Decorated P b m => G.packet μ)) polynomial w

#print axioms Decorated.apply_unit
#print axioms normalized
#print axioms normalized_word
#print axioms extend
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end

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
/-! The matrix multiplication identity really evaluates the angle
covectors on each given tangent vector, rather than just matching
the numerical determinant on the coordinate basis. -/
def aerialL (K : Type z) [Field K] (m : ℕ) (i : Fin (b+1)) :
    Chart K b m →ₗ[K] K × K where
  toFun h := speed h i
  map_add' h r := by
    cases i using Fin.cases
    · change (0:K × K) = 0+0
      rw [zero_add]
    · ext <;> simp [speed]
  map_smul' a h := by
    cases i using Fin.cases
    · change (0:K × K) = a • 0
      rw [smul_zero]
    · ext <;> simp [speed]

def pointL (K : Type z) [Field K] (t : Vertex b m) :
    Chart K b m →ₗ[K] K × K where
  toFun h := tangent h t
  map_add' h r := by
    cases t with
    | inl i => exact map_add (aerialL K m i) h r
    | inr j => ext <;> simp [tangent]
  map_smul' a h := by
    cases t with
    | inl i => exact map_smul (aerialL K m i) a h
    | inr j => ext <;> simp [tangent]

def barL (K : Type z) [Field K] : Module.End K (K × K) where
  toFun := bar
  map_add' x y := by ext <;> simp [bar,add_comm]
  map_smul' a x := by ext <;> simp [bar]

def argL (z : K × K) : (K × K) →ₗ[K] K where
  toFun v := dArg z v
  map_add' v w := by simp only [dArg,Prod.fst_add,Prod.snd_add];ring
  map_smul' a v := by
    change (z.1 * (a * v.2) - z.2 * (a * v.1))/radius z = a * ((z.1 * v.2 - z.2 * v.1)/radius z)
    ring

def formL (x : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) : Chart K b m →ₗ[K] K :=
  (argL (point x t - aerial x i)).comp (pointL K t - aerialL K m i) -
  (argL (point x t - bar (aerial x i))).comp (pointL K t - (barL K).comp (aerialL K m i))

theorem formL_apply (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) :
    formL x i t h = form x h i t := rfl

theorem Graph.angle_apply (G : Graph b m) (x h : Chart K b m) (e : Slot b m) :
    (G.rows x).mulVec h e = form x h (G.src e) (G.dst e) := by
  have hx : h = ∑ j, h j • (Pi.single j 1 : Chart K b m) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← formL_apply]
  conv_rhs => rw [hx,map_sum]
  change (∑ j, (G.rows x e j) * h j) = _
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

#print axioms formL_apply
#print axioms Graph.angle_apply
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
