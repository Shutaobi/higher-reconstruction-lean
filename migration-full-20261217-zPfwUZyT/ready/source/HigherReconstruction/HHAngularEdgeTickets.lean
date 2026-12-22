import HigherReconstruction.HHAngularEdgeDerivative
import HigherReconstruction.HHAngularEdgeTransport
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! Compile ordered flags into ordered columns, checking edge count and
the nonempty-column condition for the geometric profile. -/
variable {I A : Type*}

def modify (f : A → A) : ℕ → List A → List A
  | _,[] => []
  | 0,x::w => f x :: w
  | t+1,x::w => x :: modify f t w

@[simp] theorem modify_length (f : A → A) (t : ℕ) (w : List A) :
    (modify f t w).length = w.length := by
  induction w generalizing t with
  | nil => cases t <;> rfl
  | cons a w ih => cases t <;> simp [modify,ih]

def columns (n : ℕ) : List (ℕ × I) → List (List I)
  | [] => List.replicate n []
  | (t,i)::e => modify (i::·) t (columns n e)

@[simp] theorem columns_length (n : ℕ) (e : List (ℕ × I)) :
    (columns n e).length = n := by
  induction e with
  | nil => simp [columns]
  | cons a e ih => simp [columns,ih]

theorem modify_count (i : I) (t : ℕ) (w : List (List I)) (lt : t < w.length) :
    ((modify (i::·) t w).map List.length).sum = (w.map List.length).sum + 1 := by
  induction w generalizing t with
  | nil => simp at lt
  | cons x w ih =>
    cases t with
    | zero => simp only [modify,List.map_cons,List.sum_cons,List.length_cons];omega
    | succ t =>
      simp only [modify,List.map_cons,List.sum_cons,ih t (by simpa using lt)]
      omega

theorem columns_count (n : ℕ) (e : List (ℕ × I)) (b : ∀ a ∈ e, a.1 < n) :
    ((columns n e).map List.length).sum = e.length := by
  induction e with
  | nil => simp [columns]
  | cons a e ih =>
    rw [columns,modify_count _ _ _ (by rw [columns_length];exact b a List.mem_cons_self),
      ih (fun a h => b a (List.mem_cons_of_mem _ h)),List.length_cons]

theorem modify_get (f : A → A) (t : ℕ) (w : List A) (j : ℕ) (lt : j < w.length) :
    (modify f t w)[j]'(by rwa [modify_length]) =
      if t = j then f w[j] else w[j] := by
  induction w generalizing t j with
  | nil => simp at lt
  | cons a w ih =>
    cases t <;> cases j <;> simp [modify]
    exact ih _ _ (by simpa using lt)

def collect (j : ℕ) (e : List (ℕ × I)) : List I :=
  e.filterMap fun a => if a.1 = j then some a.2 else none

theorem columns_get (n : ℕ) (e : List (ℕ × I)) (j : ℕ) (lt : j < n) :
    (columns n e)[j]'(by rwa [columns_length]) = collect j e := by
  induction e with
  | nil => simp [columns,collect]
  | cons a e ih =>
    simp only [columns,modify_get (a.2::·) a.1 (columns n e) j (by rwa [columns_length]),ih]
    by_cases q : a.1 = j <;> simp [collect,q]

theorem columns_hit (n : ℕ) (e : List (ℕ × I)) (b : ∀ j < n, ∃ i, (j,i) ∈ e)
    (s : List I) (hs : s ∈ columns n e) : s ≠ [] := by
  obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem hs
  have lt' : j < n := by simpa using lt
  obtain ⟨i,hi⟩ := b j lt'
  have h : i ∈ collect j e := List.mem_filterMap.mpr ⟨(j,i),hi,if_pos rfl⟩
  have a := columns_get n e j lt'
  intro q
  rw [← a,q] at h
  contradiction

#print axioms columns_hit
#print axioms columns_count
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! A list of flags acts on precisely the legs of the tensor word
specified by its columns. The whole word is used, including scalar and
zero legs; no test on just the degree-one inputs. -/
variable {A I : Type*} (d : I → Module.End k (Letters k A))

def fire : List (ℕ × I) → Module.End k (Words k A)
  | [] => LinearMap.id
  | (t,i)::e => (fire e).comp (slot t (d i))

theorem fire_append (e f : List (ℕ × I)) (p : Words k A) :
    fire d (e++f) p = fire d f (fire d e p) := by
  induction e generalizing p with
  | nil => rfl
  | cons a e ih => rw [List.cons_append,fire,LinearMap.comp_apply,ih,fire,LinearMap.comp_apply]

def flags {n : ℕ} (s : Fin n → ℕ) (b : Fin n → I) := List.ofFn (fun t => (s t,b t))

theorem fire_spread {n : ℕ} (s : Fin n → ℕ) (b : Fin n → I) :
    fire d (flags s b) = spread d s b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flags,List.ofFn_succ,fire,spread,← ih]
    rfl

def tensor : List (Letters k A) → Words k A
  | [] => 1
  | a::w => letter a * tensor w

theorem tensor_basis (w : List A) :
    tensor (k:=k) (w.map (fun a => Finsupp.single a 1)) = word w := by
  induction w with
  | nil => exact word_nil.symm
  | cons a w ih => rw [List.map_cons,tensor,letter_single,one_smul,ih,← word_append];rfl

theorem tensor_slot (i : I) (j : ℕ) (w : List (Letters k A)) (l : j < w.length) :
    slot j (d i) (tensor w) = tensor (modify (d i) j w) := by
  induction w generalizing j with
  | nil => simp at l
  | cons a w ih =>
    cases j with
    | zero => rw [tensor,slot_zero,modify,tensor]
    | succ j => rw [tensor,slot_succ,ih _ (by simpa using l),modify,tensor]

#print axioms fire_spread
#print axioms tensor_slot
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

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
variable (T : Palette k I)

def tape : List (List I) → List (Letters k T.S) → Exterior k I
  | [], [] => 1
  | v::vs, a::w => Graph.hit v (T.flat a) * tape vs w
  | _,_ => 0

theorem tape_basis (v : List (List I)) (w : List T.S) :
    tape T v (w.map (fun a => Finsupp.single a 1)) = Graph.run T v w := by
  induction v generalizing w with
  | nil => cases w <;> rfl
  | cons u v ih =>
    cases w with
    | nil => rfl
    | cons a w => rw [List.map_cons,tape,T.flat_single,one_smul,ih,Graph.run]

theorem tape_nil (w : List (Letters k T.S)) :
    tape T (List.replicate w.length []) w = join T (tensor w) := by
  induction w with
  | nil => exact (map_one (join T)).symm
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ,tape,Graph.hit,ih,tensor,map_mul,join_letter]

theorem tape_modify (j : ℕ) (i : I) (u : List (List I)) (w : List (Letters k T.S)) :
    tape T (modify (i::·) j u) w = tape T u (modify (cut T i) j w) := by
  induction u generalizing w j with
  | nil => cases w <;> cases j <;> rfl
  | cons v u ih =>
    cases w with
    | nil => cases j <;> rfl
    | cons a w =>
      cases j with
      | zero =>
        rw [modify,modify,tape,tape,cut_actual,Graph.hit]
        rfl
      | succ j => rw [modify,modify,tape,tape,ih]

theorem join_fire (e : List (ℕ × I)) (w : List (Letters k T.S))
    (b : ∀ a ∈ e, a.1 < w.length) :
    join T (fire (cut T) e (tensor w)) = tape T (columns w.length e) w := by
  induction e generalizing w with
  | nil => exact (tape_nil T w).symm
  | cons a e ih =>
    rw [fire,LinearMap.comp_apply,tensor_slot _ _ _ _ (b _ List.mem_cons_self),
      ih _ (fun z hz => by rw [modify_length];exact b z (List.mem_cons_of_mem _ hz)),
      modify_length,columns,tape_modify]

theorem fire_run (e : List (ℕ × I)) (w : List T.S) (b : ∀ a ∈ e, a.1 < w.length) :
    finalProduct T (fire (cut T) e (word w)) =
      Graph.encode T (Graph.run T (columns w.length e) w) := by
  rw [← tensor_basis w,finalProduct,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    join_fire _ _ _ (fun a ha => by rw [List.length_map];exact b a ha),
    List.length_map,tape_basis]

#print axioms fire_run
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! Cartesian product of the genuine first-order monomial/permutation
labellings, one per source. No quotient by repeated labels is taken. -/
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.Unfold
open scoped Classical
variable {I : Type v} [Fintype I] [DecidableEq I]

def Sheet (I : Type v) [Fintype I] [DecidableEq I] : List Source → Type v
  | [] => PUnit
  | s :: l => Star.Label I s.n × Sheet I l

def sheetFinite (I : Type v) [Fintype I] [DecidableEq I] : ∀ l, Fintype (Sheet I l)
  | [] => inferInstanceAs (Fintype (PUnit : Type v))
  | s::l => by
    letI := sheetFinite I l
    exact inferInstanceAs (Fintype (Star.Label I s.n × Sheet I l))

attribute [instance] sheetFinite

def pasted (s : Source) (l : List Source) (a : Star.Label I s.n) (b : Sheet I l) :
    Sheet I (s::l) := (a,b)

theorem sum_sheet {V : Type*} [AddCommMonoid V] (s : Source) (l : List Source)
    (f : Sheet I (s::l) → V) :
    ∑ t, f t = ∑ a : Star.Label I s.n, ∑ b : Sheet I l, f (pasted s l a b) := by
  exact Fintype.sum_prod_type (fun t : Star.Label I s.n × Sheet I l => f t)

def output (s : Source) (a : Star.Label I s.n) : List (ℕ × I) :=
  flags s.slots (Smith.representative a.1 ∘ a.2)

def ordered : (l : List Source) → Sheet I l → List (ℕ × I)
  | [],_ => []
  | s::l,x =>
    let t : Star.Label I s.n × Sheet I l := x
    output s t.1 ++ ordered l t.2

theorem ordered_paste (s : Source) (l : List Source) (a : Star.Label I s.n) (t : Sheet I l) :
    ordered (s::l) (pasted s l a t) = output s a ++ ordered l t := rfl

theorem ordered_length (l : List Source) (x : Sheet I l) :
    (ordered l x).length = (l.map Source.n).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [ordered,List.length_append,ih]
    simp [output,flags]

theorem ordered_slots (l : List Source) (x : Sheet I l) :
    (ordered l x).map Prod.fst = l.flatMap fun s => List.ofFn s.slots := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [ordered,List.map_append,ih,List.flatMap_cons]
    simp [output,flags,List.map_ofFn,Function.comp_def]

theorem ordered_targets (l : List Source) (x : Sheet I l) (j : ℕ) :
    (∃ i, (j,i) ∈ ordered l x) ↔ ∃ v ∈ l, ∃ i, v.slots i = j := by
  rw [← show j ∈ (ordered l x).map Prod.fst ↔ ∃ i, (j,i) ∈ ordered l x from by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a,i⟩,p,rfl⟩
      exact ⟨i,p⟩
    · rintro ⟨i,p⟩
      exact ⟨(j,i),p,rfl⟩]
  rw [ordered_slots,List.mem_flatMap]
  simp [List.mem_ofFn]

#print axioms ordered_targets
#print axioms sum_sheet
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.Unfold
open Angular MvPowerSeries
open scoped Classical
variable {I : Type v} [Fintype I] [DecidableEq I]

def Cubic (l : List Source) := ∀ s ∈ l, 3 ≤ s.n

def Cubic.tail {s : Source} {l : List Source} (h : Cubic (s::l)) : Cubic l :=
  fun a e => h a (List.mem_cons_of_mem _ e)

def labels : (l : List Source) → Cubic l → Sheet I l → List (Mon I)
  | [],_,_ => []
  | s::l,h,x =>
    let t : Star.Label I s.n × Sheet I l := x
    ⟨t.1.1.val,by rw [Smith.in_layer.mp t.1.1.property];exact h s List.mem_cons_self⟩ ::
      labels l h.tail t.2

theorem labels_shape (l : List Source) (b : Cubic l) (x : Sheet I l) :
    (labels l b x).map (fun α => α.val.degree) = l.map Source.n := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [labels,List.map_cons,List.map_cons,ih]
    congr 1
    exact Smith.in_layer.mp (show Star.Label I s.n × Sheet I l from x).1.1.property

theorem labels_length (l : List Source) (b : Cubic l) (x : Sheet I l) :
    (labels l b x).length = l.length := by
  simpa using congrArg List.length (labels_shape l b x)

def amount (h : MvPowerSeries I k) {l : List Source} (b : Cubic l) (x : Sheet I l) : k :=
  ((labels l b x).map (fun α => coeff α.val h)).prod

theorem amount_paste (h : MvPowerSeries I k) (s : Source) (l : List Source) (b : Cubic (s::l))
    (a : Star.Label I s.n) (t : Sheet I l) :
    amount h b (pasted s l a t) = coeff a.1.val h * amount h b.tail t := by
  rw [amount,labels,List.map_cons,List.prod_cons]
  rfl

theorem specialize_amount (h : MvPowerSeries I k) {l : List Source} (b : Cubic l) (x : Sheet I l) :
    ((labels l b x).map (specialize h)).prod = (-1:k)^l.length * amount h b x := by
  have q (r : List (Mon I)) : (r.map (specialize h)).prod =
      (-1:k)^r.length * (r.map (fun α => coeff α.val h)).prod := by
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,
        List.length_cons,pow_succ,specialize]
      ring
  rw [q,labels_length]
  rfl

#print axioms labels_shape
#print axioms specialize_amount
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.Unfold
open MvPowerSeries
open scoped Classical
variable {I : Type v} [Fintype I] [DecidableEq I] {A : Type*}
    (d : I → Module.End k (Letters k A))

theorem vertex_tickets (h : MvPowerSeries I k) (s : Source) (x : Words k A) :
    vertex d s.slots h x =
      ∑ a : Star.Label I s.n, coeff a.1.val h • fire d (output s a) x := by
  rw [Fintype.sum_prod_type]
  simp only [vertex,integrate,LinearMap.coe_mk,AddHom.coe_mk,orbit,
    Finset.smul_sum,output,fire_spread]

theorem sheet_nil {V : Type*} [AddCommMonoid V] (f : Sheet I [] → V) :
    ∑ x, f x = f (PUnit.unit : PUnit.{v+1}) :=
  Fintype.sum_unique (fun a : PUnit.{v+1} => f a)

theorem sheet_total (h : MvPowerSeries I k) (l : List Source) (b : Cubic l) (x : Words k A) :
    sequence d h l x = ∑ a : Sheet I l, amount h b a • fire d (ordered l a) x := by
  induction l generalizing x with
  | nil =>
    rw [sheet_nil]
    change x = (1:k) • x
    exact (one_smul k x).symm
  | cons s l ih =>
    rw [sequence,vertex_tickets,ih b.tail,sum_sheet]
    simp only [map_sum,map_smul,Finset.smul_sum,amount_paste,ordered_paste,fire_append,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [mul_comm]

#print axioms vertex_tickets
#print axioms sheet_total
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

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
/-! Geometric graph template: one ordered flag list, one actual
top form and one integration functional, before an alphabet is chosen.
The ordered-vertex factorials, Koszul signs and orientation belong to
weight; the -h factors are inserted by Term.atSeries, not supplied. -/
open Graph.Angular
open scoped Classical
universe δ
variable {n : ℕ}

structure Template (K : Type z) [Field K] (k : Type u) [Field k] (n : ℕ) where
  diagram : Diagram k
  valid : Valid n diagram
  higher : 2 ≤ diagram.sources.length
  X : Type δ
  form : X → Alt K (diagram.sources.map Source.n).sum (diagram.sources.map Source.n).sum
  integrate : (X → K) → K
  empty : integrate 0 = 0
  scalar : K →+* k

namespace Template
variable {K : Type z} [Field K] (P : Template K k n) (T : Palette k I)

def top (x : P.X) : K := P.form x (fun i => Pi.single i 1)

def integrated : Diagram k :=
  ⟨P.diagram.sources,fun r => (-1:k)^P.diagram.sources.length *
      (P.scalar (P.integrate P.top) * P.diagram.coefficient r)⟩

theorem integrated_valid : Valid n P.integrated :=
  ⟨P.valid.active,P.valid.cubic,P.valid.target,P.valid.dimension,P.valid.hit⟩

variable (a : Sheet I P.diagram.sources)

theorem target_bound (p : ℕ × I) (hp : p ∈ ordered P.diagram.sources a) : p.1 < n := by
  obtain ⟨s,hs,i,r⟩ := (ordered_targets _ a p.1).mp ⟨p.2,hp⟩
  exact r ▸ P.valid.target s hs i

theorem edged (s : List I) (hs : s ∈ columns n (ordered P.diagram.sources a)) : s ≠ [] :=
  columns_hit _ _ (fun j hj => (ordered_targets _ a j).mpr (P.valid.hit j hj)) s hs

def profile : Smith.Profile I where
  valence := P.diagram.sources.map Source.n
  active := by
    rw [List.length_map]
    exact List.length_pos_iff.mpr P.valid.active
  cubic := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact P.valid.cubic s hs
  internal := List.replicate P.diagram.sources.length []
  vertices := by simp
  external := columns n (ordered P.diagram.sources a)
  edges := by
    rw [columns_count _ _ (P.target_bound a),ordered_length]
    simp
  dimension := by
    rw [columns_length,List.length_map]
    have d := P.valid.dimension
    omega

def angular : Data K T where
  shape := P.profile a
  X := P.X
  form := P.form
  forget s hs e := False.elim (P.edged a s hs e)
  integrate := P.integrate
  empty := P.empty
  scalar := P.scalar
  coefficient w := P.diagram.coefficient (w.map T.g)

def term : Term K T where
  graph := P.angular T a
  labels := labels _ P.valid.cubic a
  valence := labels_shape _ P.valid.cubic a
  nonlinear := by rw [labels_length];exact P.higher

def list := (Finset.univ : Finset (Sheet I P.diagram.sources)).toList.map (P.term T)

theorem list_arity (G : Term K T) (g : G ∈ P.list T) :
    G.graph.shape.external.length = n := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp g
  exact columns_length n (ordered _ x)

#print axioms list_arity
#print axioms integrated_valid
end Template
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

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
variable {n : ℕ}

namespace Template
variable {K : Type z} [Field K] (P : Template K k n) (T : Palette k I)
    (h : MvPowerSeries I k) (w : List T.S) (len : w.length = n)

theorem term_value (a : Sheet I P.diagram.sources) :
    ((P.term T a).atSeries h).value w =
      P.integrated.coefficient (w.map T.g) * amount h P.valid.cubic a := by
  change P.scalar (P.integrate P.top) *
    (((labels P.diagram.sources P.valid.cubic a).map (specialize h)).prod *
      P.diagram.coefficient (w.map T.g)) =
    (-1:k)^P.diagram.sources.length * (P.scalar (P.integrate P.top) *
      P.diagram.coefficient (w.map T.g)) * amount h P.valid.cubic a
  rw [specialize_amount]
  ring

include len in
theorem term_eval (a : Sheet I P.diagram.sources) :
    ((P.term T a).atSeries h).asTerm.eval w =
      P.integrated.coefficient (w.map T.g) •
        amount h P.valid.cubic a • finalProduct T
          (fire (cut T) (ordered P.diagram.sources a) (word w)) := by
  rw [fire_run T _ _ (fun p hp => by rw [len];exact P.target_bound a p hp),len,smul_smul]
  change ((P.term T a).atSeries h).value w • Graph.encode T
    (Graph.inside (List.replicate P.diagram.sources.length ([] : List I)) *
      Graph.run T (columns n (ordered _ a)) w) = _
  rw [term_value,Graph.inside_ok _ (by simp),one_mul]

include len in
theorem compiled :
    (((P.list T).map fun A => (A.atSeries h).asTerm.eval w)).sum =
      compute T h P.integrated (word w) := by
  rw [list,List.map_map,Finset.sum_map_toList,compute,LinearMap.comp_apply,
    LinearMap.comp_apply,decorate_word,map_smul,map_smul,dispatch_apply,
    sheet_total _ _ _ (show Cubic P.integrated.sources from P.valid.cubic),map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  exact P.term_eval T h w len a

#print axioms term_eval
#print axioms compiled
end Template
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! The unique one-source incidence pattern differentiates each
external argument exactly once. Its ordered flags reproduce the literal
Star.targets list used in the suspended HKR network. -/
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
variable {I : Type v} {n : ℕ}

def straight (n : ℕ) : Source := ⟨n,Fin.val⟩

theorem shifted (n : ℕ) (e : List (ℕ × I)) :
    columns (n+1) (e.map fun a => (a.1+1,a.2)) = [] :: columns n e := by
  induction e with
  | nil => rw [List.map_nil,columns,columns,List.replicate_succ]
  | cons a e ih => rw [List.map_cons,columns,ih,modify,columns]

theorem straight_cols (a : Fin n → I) :
    columns n (flags Fin.val a) = Star.targets a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let b : Fin n → I := fun t => a t.succ
    have q : flags Fin.val a =
        (0,a 0) :: (flags Fin.val b).map fun p => (p.1+1,p.2) := by
      rw [flags,List.ofFn_succ,flags,List.map_ofFn]
      rfl
    rw [q,columns,shifted,modify,ih,Star.targets,Star.targets,List.ofFn_succ]
    rfl

theorem straight_lt (a : Fin n → I) (p : ℕ × I) (hp : p ∈ flags Fin.val a) : p.1 < n := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  exact j.isLt

def oneSource (k : Type u) [Field k] (n : ℕ) : Diagram k :=
  ⟨[straight n],fun _ => -(n.factorial:k)⁻¹⟩

theorem one_valid (h : 3 ≤ n) : Valid n (oneSource k n) where
  active := by simp [oneSource]
  cubic := by simpa [oneSource,straight] using h
  target := by simp [oneSource,straight]
  dimension := by simp [oneSource,straight,add_comm]
  hit j hj := ⟨straight n,List.mem_singleton_self _,⟨j,hj⟩,rfl⟩

#print axioms straight_cols
#print axioms one_valid
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
