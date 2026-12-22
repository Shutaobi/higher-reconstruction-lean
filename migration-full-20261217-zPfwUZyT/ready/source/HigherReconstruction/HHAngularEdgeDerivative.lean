import HigherReconstruction.HHBarCFEnds
import HigherReconstruction.OddRoofDiscPotential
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
/-! The exterior derivative at a single outgoing edge is the literal
Clifford contraction by the coordinate dual. It is not an abstract
equivariant operator. -/
def D (k : Type u) [Field k] (i : I) : Module.End k (Exterior k I) :=
  (Graph.diff k i).restrictScalars k

theorem D_one (i : I) : D k i 1 = 0 := diff_one i

theorem D_cons (i j : I) (x : Exterior k I) :
    D k i (theta k j * x) = (if i=j then x else 0) - theta k j * D k i x := by
  change Graph.diff k i (theta k j * x) = _
  rw [diff_mul]
  by_cases h : i = j
  · subst j; rw [Pi.single_eq_same,one_smul,if_pos rfl];rfl
  · rw [Pi.single_eq_of_ne h,zero_smul,if_neg h];rfl

theorem D_comb (j : J) (a : J → k) (x : Exterior k J) :
    D k j (sectionOne a * x) = a j • x - sectionOne a * D k j x := by
  rw [sectionOne,Finset.sum_mul,Finset.sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,D_cons,smul_sub,smul_ite,smul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

def matrixEntry (i : I) (j : J) := (evenGL L (Pi.single i 1)) j

theorem on_wedge (j : J) (v : List I) :
    D k j (L.e (wedge k v)) =
      ∑ i, matrixEntry L i j • L.e (D k i (wedge k v)) := by
  induction v with
  | nil =>
    change D k j (L.e 1) = ∑ i, matrixEntry L i j • L.e (D k i 1)
    simp only [show L.e 1 = 1 from map_one L.toTotal.ring,D_one,map_zero,smul_zero,
      Finset.sum_const_zero]
  | cons t v ih =>
    rw [wedge_cons,L.mul,gl_theta,D_comb,ih,Finset.mul_sum]
    have pick (i : I) : L.e (if i = t then wedge k v else 0) =
        (if i = t then L.e (wedge k v) else 0) := by split <;> simp only [map_zero]
    simp only [D_cons,map_sub,pick,L.mul,gl_theta,
      smul_sub,smul_ite,smul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,mul_smul_comm]
    rfl

theorem on_span (T : Palette k I) (j : J) (x : Letters k T.S) :
    D k j (L.e (T.flat x)) =
      ∑ i, matrixEntry L i j • L.e (D k i (T.flat x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero,smul_zero,Finset.sum_const_zero]
  | add x y hx hy => simp only [map_add,hx,hy,smul_add,Finset.sum_add_distrib]
  | single a r =>
    rw [T.flat_single,← T.word_eq a,map_smul,map_smul,on_wedge,Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul,map_smul,smul_comm]

#print axioms D_comb
#print axioms on_wedge
#print axioms on_span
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
/-! Applying a linear operator in one specified input slot commutes with
transport along a letter map if the operators commute on letters. This
is on the literal finite tensor coalgebra, including the empty word. -/
variable {A B V : Type*} [AddCommGroup V] [Module k V]

theorem finite_letter (a : A) (r : k) :
    (Finsupp.single a r : Letters k A) = r • Finsupp.single a (1:k) := by
  rw [Finsupp.smul_single',mul_one]

theorem finite_word (w : FreeMonoid A) (r : k) :
    (MonoidAlgebra.single w r : Words k A) = r • word (FreeMonoid.toList w) := by
  unfold word
  rw [show FreeMonoid.ofList (FreeMonoid.toList w) = w from rfl,
    MonoidAlgebra.smul_single,smul_eq_mul,mul_one]

theorem words_ext {x y : Words k A →ₗ[k] V} (h : ∀ w, x (word w) = y (word w)) : x = y := by
  apply Finsupp.lhom_ext
  intro w r
  change x (MonoidAlgebra.single w r) = y (MonoidAlgebra.single w r)
  rw [finite_word,map_smul,map_smul,h]

def linearize (f : List A → V) : Words k A →ₗ[k] V :=
  Finsupp.linearCombination k (fun w : FreeMonoid A => f (FreeMonoid.toList w))

theorem linearize_word (f : List A → V) (w : List A) :
    linearize (k:=k) f (word w) = f w :=
  (Finsupp.linearCombination_single k 1 (FreeMonoid.ofList w)
    (v:=fun d : FreeMonoid A => f (FreeMonoid.toList d))).trans (one_smul k _)

def slotBasis (d : Module.End k (Letters k A)) : ℕ → List A → Words k A
  | _,[] => 0
  | 0,a::w => letter (d (Finsupp.single a 1)) * word w
  | n+1,a::w => word [a] * slotBasis d n w

def slot (n : ℕ) (d : Module.End k (Letters k A)) : Module.End k (Words k A) :=
  linearize (slotBasis d n)

theorem slot_word (n : ℕ) (d : Module.End k (Letters k A)) (w : List A) :
    slot n d (word w) = slotBasis d n w := linearize_word _ _

theorem on_tensors (d : Module.End k (Words k A))
    (f : Letters k A →ₗ[k] Words k A) (g : Module.End k (Words k A))
    (a : ∀ (x : A) (y : List A),
      d (word (x :: y)) = f (Finsupp.single x 1) * g (word y))
    (p : Letters k A) (q : Words k A) :
    d (letter p * q) = f p * g q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p t hp ht => rw [map_add,add_mul,map_add,hp,ht,map_add,add_mul]
  | single x r =>
    rw [finite_letter,map_smul,map_smul,smul_mul_assoc,map_smul,smul_mul_assoc]
    congr 1
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q t hq ht => rw [mul_add,map_add,hq,ht,map_add,mul_add]
    | single y s =>
      change d (letter (Finsupp.single x 1) * MonoidAlgebra.single y s) =
        _ * g (MonoidAlgebra.single y s)
      rw [finite_word,letter_single,one_smul,mul_smul_comm,← word_append,map_smul,
        map_smul,mul_smul_comm]
      exact congrArg (s • ·) (a x (FreeMonoid.toList y))

theorem slot_zero (d : Module.End k (Letters k A)) (p : Letters k A) (q : Words k A) :
    slot 0 d (letter p * q) = letter (d p) * q := by
  apply on_tensors (slot 0 d) (letter.comp d) LinearMap.id
  exact fun x y => slot_word _ _ _

theorem slot_succ (n : ℕ) (d : Module.End k (Letters k A)) (p : Letters k A) (q : Words k A) :
    slot (n+1) d (letter p * q) = letter p * slot n d q := by
  apply on_tensors (slot (n+1) d) letter (slot n d)
  intro x y
  rw [slot_word,slotBasis,slot_word,letter_single,one_smul]

#print axioms slot_zero
#print axioms slot_succ
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {A B I : Type*} [Fintype I]
    (U : Letters k A →ₗ[k] Letters k B)
    (d : I → Module.End k (Letters k A)) (e : Module.End k (Letters k B))
    (c : I → k)

theorem slot_on_word (h : ∀ x, e (U x) = ∑ i, c i • U (d i x)) (n : ℕ) (w : List A) :
    slot n e ((diagonal U) (word w)) =
      ∑ i, c i • diagonal U (slot n (d i) (word w)) := by
  induction w generalizing n with
  | nil =>
    rw [word_nil,map_one]
    simp only [← word_nil, slot_word, slotBasis, map_zero, smul_zero, Finset.sum_const_zero]
  | cons a w ih =>
    have wh : (word (a::w) : Words k A) = letter (Finsupp.single a 1) * word w := by
      rw [letter_single,one_smul,← word_append];rfl
    rw [wh,map_mul,diagonal_letter]
    cases n with
    | zero =>
      rw [slot_zero,h,map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [slot_zero,map_mul,diagonal_letter,map_smul,smul_mul_assoc]
    | succ n =>
      rw [slot_succ,ih,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [slot_succ,map_mul,diagonal_letter,mul_smul_comm]

theorem slot_natural (h : ∀ x, e (U x) = ∑ i, c i • U (d i x)) (n : ℕ) (x : Words k A) :
    slot n e ((diagonal U) x) = ∑ i, c i • diagonal U (slot n (d i) x) := by
  let G := (diagonal U).toLinearMap
  have q : (slot n e).comp G = ∑ i, c i • (G.comp (slot n (d i))) := by
    apply words_ext
    intro w
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact slot_on_word U d e c h n w
  have z := LinearMap.congr_fun q x
  rw [LinearMap.sum_apply] at z
  simp only [LinearMap.smul_apply] at z
  exact z

#print axioms slot_on_word
#print axioms slot_natural
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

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
/-! The finite coordinate letters really carry the above operators;
no projection onto a hand-picked subspace of normalized inputs. -/
variable (T : Palette k I) (R : Palette k J)

theorem flat_layer {p : ℤ} {x : Exterior k I} (h : x ∈ Graph.layer k I p) :
    T.flat (Graph.encode T x) = x := by
  have hx : x ∈ Submodule.span k T.S := by
    refine (Submodule.span_le.mpr ?_ : Graph.layer k I p ≤ Submodule.span k T.S) h
    rintro _ ⟨v,_,rfl⟩
    exact T.span ⟨v,rfl⟩
  refine Submodule.span_induction (p:=fun y _ => T.flat (Graph.encode T y) = y) ?_ ?_ ?_ ?_ hx
  · intro y hy
    let a : T.S := ⟨y,hy⟩
    have w : T.basic (a,0) = y := T.basic_axis a
    change T.flat (forget (T.basic.repr y)) = y
    rw [← w,Module.Basis.repr_self,forget_single,T.flat_single,one_smul]
    exact w.symm
  · simp only [map_zero]
  · intro x y _ _ a b;rw [map_add,map_add,a,b]
  · intro c x _ a;rw [map_smul,map_smul,a]

def cut (i : I) : Module.End k (Letters k T.S) :=
  (Graph.encode T).comp ((D k i).comp T.flat)

theorem cut_actual (i : I) (x : Letters k T.S) :
    T.flat (cut T i x) = D k i (T.flat x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
  | single a r =>
    rw [cut,LinearMap.comp_apply,LinearMap.comp_apply,T.flat_single,← T.word_eq a,map_smul]
    exact flat_layer T (Submodule.smul_mem _ _ (diff_wedge i (T.repr a)))

theorem cut_chain (L : Unary.Strict (evenWeights k I) (evenWeights k J)) (j : J)
    (x : Letters k T.S) :
    cut R j (finiteLinear L T R x) =
      ∑ i, matrixEntry L i j • finiteLinear L T R (cut T i x) := by
  apply flat_injective R
  rw [cut_actual,finite_representatives,map_sum,on_span]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul,finite_representatives,cut_actual]

#print axioms flat_layer
#print axioms cut_actual
#print axioms cut_chain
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
/-! Ordered polarization, including repeated labels. Working with all
permutations rather than distinct monomials removes any choice of a
stabilizer or division by the size of an orbit. -/
open HigherReconstruction.Characteristic.Unfold MvPowerSeries
variable {I J W : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} [AddCommGroup W] [Module k W]

theorem occurrences (a : Fin n → I) (i : I) :
    Smith.ind a i = Fintype.card {p // a p = i} := by
  simp only [Smith.ind,Finsupp.finset_sum_apply,Finsupp.single_apply,Fintype.card_subtype,
    ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem reordering {a b : Fin n → I} (h : Smith.ind a = Smith.ind b) :
    ∃ σ : Equiv.Perm (Fin n), a ∘ σ = b := by
  let e : ∀ i, {p // b p = i} ≃ {p // a p = i} := fun i =>
    Fintype.equivOfCardEq (by rw [← occurrences,← occurrences,h])
  refine ⟨((Equiv.sigmaFiberEquiv b).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv a),?_⟩
  exact funext fun p => (e (b p) ⟨p,rfl⟩).property

def orbit (a : Fin n → I) (f : (Fin n → I) → W) : W :=
  ∑ σ : Equiv.Perm (Fin n), f (a ∘ σ)

theorem orbit_eq {a b : Fin n → I} (h : Smith.ind a = Smith.ind b)
    (f : (Fin n → I) → W) : orbit a f = orbit b f := by
  obtain ⟨σ,rfl⟩ := reordering h
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro τ
  rfl

def integrate (f : (Fin n → I) → W) : MvPowerSeries I k →ₗ[k] W where
  toFun h := ∑ α : ↥(Smith.layer I n), coeff α.val h • orbit (Smith.representative α) f
  map_add' x y := by simp only [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply,map_smul,Finset.smul_sum,smul_eq_mul,mul_smul]

theorem integrate_exact (f : (Fin n → I) → W) (h : MvPowerSeries I k) :
    integrate f (homogeneousComponent n h) = integrate f h := by
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_homogeneousComponent,if_pos (Smith.in_layer.mp α.property)]

theorem expand_degree (h : MvPowerSeries I k) (n : ℕ) :
    homogeneousComponent n h =
      ∑ α : ↥(Smith.layer I n), monomial α.val (coeff α.val h) := by
  classical
  apply MvPowerSeries.ext
  intro a
  rw [coeff_homogeneousComponent,map_sum]
  by_cases ha : a.degree = n
  · let x : ↥(Smith.layer I n) := ⟨a,Smith.in_layer.mpr ha⟩
    rw [if_pos ha,Finset.sum_eq_single x,coeff_monomial,if_pos (show a = x.val from rfl)]
    · intro y _ hy
      rw [coeff_monomial,if_neg (show a ≠ y.val from fun e => hy (Subtype.ext e.symm))]
    · simp
  · rw [if_neg ha]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have e : a ≠ y.val := fun he => ha (he ▸ Smith.in_layer.mp y.property)
    rw [coeff_monomial,if_neg e]

theorem integrate_single (f : (Fin n → I) → W) (a : Fin n → I) (r : k) :
    integrate f (monomial (Smith.ind a) r) = r • orbit a f := by
  classical
  let x : ↥(Smith.layer I n) := ⟨Smith.ind a,Smith.in_layer.mpr (Smith.ind_degree a)⟩
  change (∑ α : ↥(Smith.layer I n), coeff α.val (monomial (Smith.ind a) r) •
    orbit (Smith.representative α) f) = _
  rw [Finset.sum_eq_single x,coeff_monomial,if_pos (show x.val = Smith.ind a from rfl)]
  · rw [orbit_eq (a:=Smith.representative x) (b:=a) (Smith.represents x)]
  · intro y _ hy
    rw [coeff_monomial,if_neg (show y.val ≠ Smith.ind a from fun e => hy (Subtype.ext e)),zero_smul]
  · simp

#print axioms reordering
#print axioms orbit_eq
#print axioms expand_degree
#print axioms integrate_single
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! Contraction at one internal vertex, with arbitrary symmetric
polynomial degree n, and arbitrary output in a k-vector space. -/
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.OddRoof.DiscChart
open MvPowerSeries
variable {I J W : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {n : ℕ} [AddCommGroup W] [Module k W]

def mixEdges (D : I → J → k) (f : (Fin n → I) → W) (b : Fin n → J) : W :=
  ∑ a : Fin n → I, (∏ i, D (a i) (b i)) • f a

theorem orbit_mono (D : I → J → k) (b : Fin n → J) (f : (Fin n → I) → W) (c : k) :
    integrate f (pull D (monomial (Smith.ind b) c)) =
      c • orbit b (mixEdges D f) := by
  classical
  rw [mono_expansion,map_sum]
  simp only [integrate_single,orbit,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  unfold mixEdges
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I))
  intro a
  change ((∏ i, D (a i) (b i)) * c) • f (a ∘ σ) =
    c • ((∏ i, D (a (σ i)) (b (σ i))) • f (a ∘ σ))
  rw [Equiv.prod_comp σ (fun i => D (a i) (b i)),smul_smul,mul_comm]

theorem polar_change (D : I → J → k) (h : MvPowerSeries J k) (f : (Fin n → I) → W) :
    integrate f (pull D h) = integrate (mixEdges D f) h := by
  conv_lhs => rw [← integrate_exact,homogeneous_pull,expand_degree]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  change integrate f ((pull D) (monomial a.val (coeff a.val h))) =
    coeff a.val h • orbit (Smith.representative a) (mixEdges D f)
  have e := orbit_mono D (Smith.representative a) f (coeff a.val h)
  rwa [Smith.represents] at e

theorem polar_at_map {U : Type*} [AddCommGroup U] [Module k U]
    (h : MvPowerSeries I k) (f : (Fin n → I) → W) (L : W →ₗ[k] U) :
    integrate (fun a => L (f a)) h = L (integrate f h) := by
  simp only [integrate,LinearMap.coe_mk,AddHom.coe_mk,orbit,map_sum,map_smul]

#print axioms mixEdges
#print axioms orbit_mono
#print axioms polar_change
#print axioms polar_at_map
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! Applying all derivatives produced by one scalar vertex. The slots
may repeat; the order is part of the graph. The source-free finite sum
is precisely the image of the dual homogeneous piece under pullback. -/
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.OddRoof.DiscChart
open MvPowerSeries
variable {I J A B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {n : ℕ} (d : I → Module.End k (Letters k A)) (e : J → Module.End k (Letters k B))
    (U : Letters k A →ₗ[k] Letters k B) (D : I → J → k)

def spread : {n : ℕ} → (Fin n → ℕ) → (Fin n → I) → Module.End k (Words k A)
  | 0,_,_ => LinearMap.id
  | n+1,o,a =>
    (spread (n:=n) (fun t => o t.succ) (fun t => a t.succ)).comp (slot (o 0) (d (a 0)))

theorem spread_natural (h : ∀ j x, e j (U x) = ∑ i, D i j • U (d i x))
    (o : Fin n → ℕ) (b : Fin n → J) (x : Words k A) :
    spread e o b (diagonal U x) = mixEdges D
      (fun a => diagonal U (spread d o a x)) b := by
  induction n generalizing x with
  | zero => simp [spread,mixEdges]
  | succ n ih =>
    rw [spread,LinearMap.comp_apply,slot_natural U d (e (b 0)) (fun i => D i (b 0)) (h _),
      map_sum,mixEdges,sum_cons]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul,ih,mixEdges,Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [smul_smul,Fin.prod_univ_succ,spread]
    simp only [LinearMap.comp_apply,Fin.cons_zero,Fin.cons_succ]

def vertex (o : Fin n → ℕ) (h : MvPowerSeries I k) (x : Words k A) : Words k A :=
  integrate (fun a => spread d o a x) h

theorem vertex_natural (hc : ∀ j x, e j (U x) = ∑ i, D i j • U (d i x))
    (o : Fin n → ℕ) (h : MvPowerSeries J k) (x : Words k A) :
    vertex e o h (diagonal U x) = diagonal U (vertex d o (pull D h) x) := by
  have hx : (fun b => spread e o b (diagonal U x)) =
      mixEdges D (fun a => diagonal U (spread d o a x)) :=
    funext fun b => spread_natural d e U D hc o b x
  rw [vertex,vertex,hx,← polar_change]
  exact polar_at_map _ (fun a => spread d o a x) (diagonal U).toLinearMap

structure Source where
  n : ℕ
  slots : Fin n → ℕ

def sequence (h : MvPowerSeries I k) : List Source → Words k A → Words k A
  | [],x => x
  | a::s,x => sequence h s (vertex d a.slots h x)

theorem sequence_natural (hc : ∀ j x, e j (U x) = ∑ i, D i j • U (d i x))
    (G : List Source) (h : MvPowerSeries J k) (x : Words k A) :
    sequence e h G (diagonal U x) = diagonal U (sequence d (pull D h) G x) := by
  induction G generalizing x with
  | nil => rfl
  | cons a G ih => rw [sequence,sequence,vertex_natural d e U D hc,ih]

#print axioms spread_natural
#print axioms vertex_natural
#print axioms sequence_natural
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.BarTriangular
universe u v
variable {k : Type u} [Field k]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
/-! Common shape weights can depend on the entire input degree tuple
(including Koszul crossings), not only on its total degree. -/
variable {A B : Type*}

def decorate (g : A → ℤ) (w : List ℤ → k) : Module.End k (Words k A) :=
  linearize (fun a => w (a.map g) • word a)

theorem decorate_word (g : A → ℤ) (w : List ℤ → k) (a : List A) :
    decorate g w (word a) = w (a.map g) • word a := linearize_word _ _

theorem decorate_first (g : A → ℤ) (w : List ℤ → k) (a : A) (x : Words k A) :
    decorate g w (word [a] * x) = word [a] * decorate g (fun r => w (g a :: r)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | single y s =>
    change decorate g w (word [a] * MonoidAlgebra.single y s) =
      word [a] * decorate g (fun r => w (g a :: r)) (MonoidAlgebra.single y s)
    rw [finite_word,mul_smul_comm,map_smul,map_smul,mul_smul_comm,
      ← word_append,decorate_word,decorate_word,mul_smul_comm,← word_append]
    rfl

theorem decorate_grade (g : A → ℤ) (w : List ℤ → k) (i : ℤ)
    (p : Letters k A) (hp : ∀ a ∈ p.support, g a = i) (x : Words k A) :
    decorate g w (letter p * x) = letter p * decorate g (fun r => w (i :: r)) x := by
  have h : p = ∑ a ∈ p.support, p a • Finsupp.single a 1 := by
    conv_lhs => rw [← Finsupp.sum_single p]
    exact Finset.sum_congr rfl (fun a _ => finite_letter _ _)
  rw [h,map_sum,Finset.sum_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [map_smul,letter_single,one_smul,smul_mul_assoc,map_smul,smul_mul_assoc,
    decorate_first,hp a ha]

theorem decorate_natural (g : A → ℤ) (t : B → ℤ)
    (U : Letters k A →ₗ[k] Letters k B)
    (h : ∀ i j, j ∈ (U (Finsupp.single i 1)).support → t j = g i)
    (w : List ℤ → k) (x : Words k A) :
    decorate t w (diagonal U x) = diagonal U (decorate g w x) := by
  have q : (decorate t w).comp (diagonal U).toLinearMap =
      (diagonal U).toLinearMap.comp (decorate g w) := by
    apply words_ext
    intro a
    change decorate t w (diagonal U (word a)) = diagonal U (decorate g w (word a))
    induction a generalizing w with
    | nil => rw [decorate_word,word_nil,map_smul,map_one,← word_nil,decorate_word];rfl
    | cons i a ih =>
      have r : word (k:=k) (i::a) = word [i] * word a := word_append [i] a
      rw [r,map_mul,decorate_first,diagonal_word U [i],List.map_singleton,List.prod_singleton,
        decorate_grade _ _ _ _ (h i),ih,map_mul,diagonal_word U [i],
        List.map_singleton,List.prod_singleton]
  exact LinearMap.congr_fun q x

#print axioms decorate_grade
#print axioms decorate_natural
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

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
/-! Recombine all decorated exterior slots by the actual ordered
exterior product, remaining in Laurent exponent zero. -/
variable (T : Palette k I) (R : Palette k J)

def join : Words k T.S →ₐ[k] Exterior k I :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun a : T.S => a.val)

theorem join_word (w : List T.S) :
    join T (word w) = (w.map fun i => i.val).prod := by
  rw [join,word,MonoidAlgebra.lift_single,one_smul,FreeMonoid.lift_apply]
  rfl

theorem join_letter (x : Letters k T.S) : join T (letter x) = T.flat x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y a b => rw [map_add,map_add,a,b,map_add]
  | single a r => rw [letter_single,map_smul,join_word,List.map_singleton,List.prod_singleton,T.flat_single]

theorem join_layer (w : List T.S) :
    join T (word w) ∈ Graph.layer k I ((w.map T.size).sum:ℤ) := by
  induction w with
  | nil => rw [word_nil,map_one]; exact layer_one
  | cons i w h =>
    rw [show i::w=[i]++w from rfl,word_append,map_mul,join_word T [i],
      List.map_singleton,List.prod_singleton]
    change _ ∈ Graph.layer k I (((T.size i + (w.map T.size).sum:ℕ)):ℤ)
    rw [Nat.cast_add]
    exact layer_mul (show i.val ∈ Graph.layer k I (T.size i:ℤ) by
      rw [← T.word_eq i];exact layer_gen _) h

def finalProduct : Words k T.S →ₗ[k] Letters k T.S :=
  (Graph.encode T).comp (join T).toLinearMap

theorem unflat_join (p : Words k T.S) : T.flat (finalProduct T p) = join T p := by
  have z : T.flat.comp (finalProduct T) = (join T).toLinearMap :=
    words_ext fun w => flat_layer T (join_layer T w)
  exact LinearMap.congr_fun z p

variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

theorem join_change (p : Words k T.S) :
    join R (diagonal (finiteLinear L T R).toLinearMap p) = L.e (join T p) := by
  let g := (finiteLinear L T R).toLinearMap
  have r : (join R).toLinearMap.comp (diagonal g).toLinearMap = L.e.toLinearMap.comp
      (join T).toLinearMap := by
    apply words_ext
    intro w
    change join R (diagonal g (word w)) = L.e (join T (word w))
    induction w with
    | nil => rw [word_nil,map_one,map_one,map_one];exact (map_one L.toTotal.ring).symm
    | cons a w ih =>
      have wh : (word (a::w) : Words k T.S) = HigherReconstruction.BarTriangular.letter (Finsupp.single a 1) * word w := by
        rw [letter_single,one_smul,← word_append];rfl
      rw [wh,map_mul,diagonal_letter,map_mul,join_letter,ih,map_mul,join_letter,L.mul]
      exact congrArg (· * _) (finite_representatives L T R _)
  exact LinearMap.congr_fun r p

theorem final_natural (p : Words k T.S) :
    finalProduct R (diagonal (finiteLinear L T R).toLinearMap p) =
      finiteLinear L T R (finalProduct T p) := by
  apply flat_injective R
  rw [unflat_join,finite_representatives,unflat_join,join_change]

theorem finite_grades (i : T.S) (j : R.S)
    (h : j ∈ (finiteLinear L T R (Finsupp.single i 1)).support) : R.g j = T.g i := by
  classical
  change j ∈ (forget (letters L T R (place 0 (Finsupp.single i 1)))).support at h
  rw [forget,place_single,Finsupp.lmapDomain_apply] at h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact (preserves L T R _ _ hz).1

#print axioms join_change
#print axioms final_natural
#print axioms finite_grades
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
/-! Pick any finite arity in a tensor word without assuming a bound
on the whole collection of rows. This also handles the zero-arity word. -/
variable {A B V : Type*} [AddCommGroup V] [Module k V]

def window (A : Type*) (k : Type*) [Field k] (n : ℕ) : Module.End k (Words k A) :=
  decorate (fun _ => 0) (fun r => if r.length = n then (1:k) else 0)

theorem window_word (n : ℕ) (w : List A) :
    window A k n (word w) = if w.length = n then word w else 0 := by
  rw [window,decorate_word,List.length_map]
  split <;> simp

theorem equal_on_arity {f r : Words k B →ₗ[k] V} (U : Letters k A →ₗ[k] Letters k B)
    (w : List A) (h : ∀ v : List B, v.length = w.length → f (word v) = r (word v)) :
    f (diagonal U (word w)) = r (diagonal U (word w)) := by
  have proj : f.comp (window B k w.length) = r.comp (window B k w.length) := by
    apply words_ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,window_word]
    split
    · exact h v ‹_›
    · rw [map_zero,map_zero]
  have z : window B k w.length (diagonal U (word w)) =
      diagonal U (window A k w.length (word w)) :=
    decorate_natural (fun _ => 0) (fun _ => 0) U (fun _ _ _ => rfl) _ _
  rw [window_word,if_pos rfl] at z
  have e := LinearMap.congr_fun proj (diagonal U (word w))
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,z] at e

#print axioms equal_on_arity
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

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
/-! A uniform admissible scalar graph acts on every palette by the
same ordered list of outgoing flags with target slots. Coefficients may
depend on the entire list of input degrees (hence all grading signs).
The fixed internal weight, orientations, signs and vertex factorials can
be combined in that coefficient; none depends on an edge label.
Any edge into a scalar vertex differentiates a constant and hence is
discarded. A binary product is the no-source graph with binary sign. -/
open HigherReconstruction.OddRoof.DiscChart
open Graph.Angular

structure Diagram (k : Type*) [Field k] where
  sources : List Source
  coefficient : List ℤ → k

def vertexLin (T : Palette k I) (s : Source) (h : MvPowerSeries I k) :
    Module.End k (Words k T.S) := integrate (spread (cut T) s.slots) h

theorem vertexLin_apply (T : Palette k I) (s : Source) (h : MvPowerSeries I k) (x : Words k T.S) :
    vertexLin T s h x = vertex (cut T) s.slots h x :=
  (polar_at_map h (spread (cut T) s.slots)
    (LinearMap.applyₗ (R:=k) (M₂:=Words k T.S) x)).symm

def dispatch (T : Palette k I) (h : MvPowerSeries I k) :
    List Source → Module.End k (Words k T.S)
  | [] => LinearMap.id
  | a::s => (dispatch T h s).comp (vertexLin T a h)

theorem dispatch_apply (T : Palette k I) (h : MvPowerSeries I k) (G : List Source)
    (x : Words k T.S) : dispatch T h G x = sequence (cut T) h G x := by
  induction G generalizing x with
  | nil => rfl
  | cons a G ih => rw [dispatch,LinearMap.comp_apply,vertexLin_apply,ih,sequence]

def compute (T : Palette k I) (h : MvPowerSeries I k) (p : Diagram k) :
    Words k T.S →ₗ[k] Letters k T.S :=
  (finalProduct T).comp ((dispatch T h p.sources).comp (decorate T.g p.coefficient))

variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (T : Palette k I) (R : Palette k J)

theorem compute_change (h : MvPowerSeries J k) (p : Diagram k) (x : Words k T.S) :
    compute R h p (diagonal (finiteLinear L T R).toLinearMap x) =
      finiteLinear L T R (compute T (changeVars (evenGL L) h) p x) := by
  simp only [compute,LinearMap.comp_apply,dispatch_apply]
  rw [decorate_natural T.g R.g _ (finite_grades T R L),
    sequence_natural (cut T) (cut R) (finiteLinear L T R).toLinearMap
      (matrixEntry L) (cut_chain T R L),final_natural]
  rfl

def batch (T : Palette k I) (h : MvPowerSeries I k) (G : List (Diagram k)) :=
  (G.map (compute T h)).sum

theorem batch_change (h : MvPowerSeries J k) (G : List (Diagram k)) (x : Words k T.S) :
    batch R h G (diagonal (finiteLinear L T R).toLinearMap x) =
      finiteLinear L T R (batch T (changeVars (evenGL L) h) G x) := by
  induction G with
  | nil => exact (map_zero _).symm
  | cons p G ih =>
    simp only [batch,List.map_cons,List.sum_cons,LinearMap.add_apply] at *
    rw [compute_change,ih,map_add]

#print axioms vertexLin_apply
#print axioms compute_change
#print axioms batch_change
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
