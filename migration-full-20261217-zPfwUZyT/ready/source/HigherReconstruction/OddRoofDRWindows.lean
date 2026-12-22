import HigherReconstruction.OddRoofInterval
import HigherReconstruction.OddRoofPolyConv
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import HigherReconstruction.OddRoofPolyBound
import HigherReconstruction.OddRoofPolyTime
import HigherReconstruction.OddRoofPolyGauge
import HigherReconstruction.OddRoofPolyMaster
import HigherReconstruction.OddRoofPolySimplex
import HigherReconstruction.OddRoofDRSelected

/-! The two actual quotient polynomial MC interval equations, their
vertex faces, and the comparison of components on the selected chart.
Only the same external hypotheses as OddRoofDRSelected are used. -/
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
set_option maxHeartbeats 1300000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace IntervalQuotient
open Finset
variable {P : Palette k I} {M p q : ℤ} {j : Side} {m : ℕ}


section
/-! Actual quotient differential and bracket at every positive-tail
cut. In particular, the bracket is bilinear on quotient classes, not
an operation defined by a supplied choice of representatives. -/


section
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module k X] [Module k Y] [Module k Z]
  (A : Submodule k X) (B : Submodule k Y) (C : Submodule k Z)
  (F : X →ₗ[k] Y →ₗ[k] Z)
  (h₁ : ∀ x ∈ A, ∀ y, F x y ∈ C) (h₂ : ∀ x y, y ∈ B → F x y ∈ C)

def right : X →ₗ[k] (Y ⧸ B) →ₗ[k] Z ⧸ C where
  toFun x := B.mapQ C (F x) (fun y hy => h₂ x y hy)
  map_add' x y := by
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩ := B.mkQ_surjective q
    change C.mkQ (F (x+y) z) = C.mkQ (F x z) + C.mkQ (F y z)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' t x := by
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩ := B.mkQ_surjective q
    change C.mkQ (F (t • x) z) = t • C.mkQ (F x z)
    rw [map_smul,LinearMap.smul_apply,map_smul]

def bilinear : (X ⧸ A) →ₗ[k] (Y ⧸ B) →ₗ[k] Z ⧸ C :=
  A.liftQ (right B C F h₂) (by
    intro x hx
    apply LinearMap.ext
    intro q
    obtain ⟨y,rfl⟩ := B.mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero C).mpr (h₁ x hx y))

theorem bilinear_apply (x : X) (y : Y) :
    bilinear A B C F h₁ h₂ (A.mkQ x) (B.mkQ y) = C.mkQ (F x y) := rfl
end

def cut (P : Palette k I) (j : Side) (M p : ℤ) (m : ℕ) :
    Pos P j M p →ₗ[k] Trunc P j M p m := (layer P j M p m).mkQ

def D [CharZero k] (P : Palette k I) (j : Side) (M p : ℤ) : Pos P j M p →ₗ[k] Pos P j M (p+1) :=
  ((dAt P j p).comp (Pos P j M p).subtype).codRestrict _ (fun x => tail_d P x.property)

def B (P : Palette k I) (j : Side) (M p q : ℤ) :
    Pos P j M p →ₗ[k] Pos P j M q →ₗ[k] Pos P j M (p+q) where
  toFun x := (((bracketL (wt j.parity P.g) p q x.val).comp
    (Pos P j M q).subtype).codRestrict _ (by
      intro y
      rw [LinearMap.comp_apply,bracketL_eval]
      exact tail_mono P (show 1 ≤ (1:ℤ)+1 by decide) (tail_bracket P x.property y.property)))
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (congrArg (fun f : Module.End k (Arrays P) => f z.val)
      (map_add (bracketL (wt j.parity P.g) p q) x.val y.val))
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (congrArg (fun f : Module.End k (Arrays P) => f z.val)
      (map_smul (bracketL (wt j.parity P.g) p q) c x.val))

theorem B_val (x : Pos P j M p) (y : Pos P j M q) :
    (B P j M p q x y).val = br P j p q x.val y.val := bracketL_eval _ _ _ _ _

def d [CharZero k] (P : Palette k I) (j : Side) (M p : ℤ) (m : ℕ) :
    Trunc P j M p m →ₗ[k] Trunc P j M (p+1) m :=
  (layer P j M p m).mapQ (layer P j M (p+1) m) (D P j M p)
    (fun _ hx => tail_d P (show _ ∈ tail P j M ((m:ℤ)+1) p from hx))

def b (P : Palette k I) (j : Side) (M p q : ℤ) (m : ℕ) :
    Trunc P j M p m →ₗ[k] Trunc P j M q m →ₗ[k] Trunc P j M (p+q) m :=
  bilinear (layer P j M p m) (layer P j M q m) (layer P j M (p+q) m)
    (B P j M p q) (by
      intro x hx y
      change (B P j M p q x y).val ∈ tail P j M ((m:ℤ)+1) (p+q)
      rw [B_val]
      exact tail_mono P (show (m:ℤ)+1 ≤ (m:ℤ)+1+1 by omega) (tail_bracket P hx y.property))
    (by
      intro x y hy
      change (B P j M p q x y).val ∈ tail P j M ((m:ℤ)+1) (p+q)
      rw [B_val]
      exact tail_mono P (show (m:ℤ)+1 ≤ 1+((m:ℤ)+1) by omega) (tail_bracket P x.property hy))

theorem cut_d [CharZero k] (x : Pos P j M p) :
    d P j M p m (cut P j M p m x) = cut P j M (p+1) m (D P j M p x) := rfl

theorem cut_b (x : Pos P j M p) (y : Pos P j M q) :
    b P j M p q m (cut P j M p m x) (cut P j M q m y) =
      cut P j M (p+q) m (B P j M p q x y) := rfl

#print axioms bilinear_apply
#print axioms B_val
#print axioms cut_d
#print axioms cut_b
end

section
/-! Evaluation of the completed one-simplex at 0 and 1 on each actual
polynomial quotient. No uniform finite bound on all coefficients. -/


def coeff (x : coeffSpace P j M p) (n : ℕ) : Pos P j M p :=
  ⟨x.val n,(show Adic P j M p x.val from x.property).pos n⟩

def sumTerms (q : Poly P j M p m) : Trunc P j M p m := ∑ n ∈ q.support, q n

theorem zero_eval (x : coeffSpace P j M p) (m : ℕ) :
    cut P j M p m (coeff x 0) = polyAt P x m 0 := rfl

variable [CharZero k]

def finish (x : coeffSpace P j M p) : Pos P j M p :=
  ⟨atOne P x,(atOne_spec P x).1⟩

theorem one_eval (x : coeffSpace P j M p) (m : ℕ) :
    cut P j M p m (finish x) = sumTerms (polyAt P x m) := by
  obtain ⟨N,hN⟩ := (atOne_spec P x).2 m
  let v := polyAt P x m
  let n := max N (v.support.sup id + 1)
  have e : cut P j M p m (finish x) =
      cut P j M p m (∑ i ∈ range n, coeff x i) := by
    apply (Submodule.Quotient.eq (layer P j M p m)).mpr
    change atOne P x - (∑ i ∈ range n, coeff x i).val ∈ tail P j M ((m:ℤ)+1) p
    rw [Submodule.coe_sum]
    exact hN n (le_max_left _ _)
  rw [e,map_sum]
  change (∑ i ∈ range n, v i) = ∑ i ∈ v.support, v i
  symm
  apply Finset.sum_subset
  · intro i hi
    have hi' : i ≤ v.support.sup id := Finset.le_sup (f:=id) hi
    apply mem_range.mpr
    dsimp [n]
    omega
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

theorem sep (x y : Pos P j M p) :
    x.val = y.val ↔ ∀ m, cut P j M p m x = cut P j M p m y := by
  constructor
  · intro h
    rw [show x = y from Subtype.ext h]
    exact fun _ => rfl
  intro h
  have e : toLimit P j M p x = toLimit P j M p y := Subtype.ext (funext h)
  exact congrArg Subtype.val (toLimit_injective P e)

theorem sep_zero (x : Pos P j M p) :
    x.val = 0 ↔ ∀ m, cut P j M p m x = 0 := by
  simpa only [map_zero,Submodule.coe_zero] using sep x 0

theorem initial_iff (x : coeffSpace P j M p) (G : Pos P j M p) :
    x.val 0 = G.val ↔ ∀ m, polyAt P x m 0 = cut P j M p m G :=
  sep (coeff x 0) G

theorem final_iff (x : coeffSpace P j M p) (F : Pos P j M p) :
    Reaches P j M p x.val F.val ↔
      ∀ m, sumTerms (polyAt P x m) = cut P j M p m F := by
  simp only [← one_eval,← sep]
  exact ⟨fun h => reaches_unique P (atOne_spec P x).2 h,fun h =>
    h ▸ (show Reaches P j M p x.val (finish x).val from (atOne_spec P x).2)⟩

#print axioms zero_eval
#print axioms one_eval
#print axioms sep_zero
#print axioms initial_iff
#print axioms final_iff
end

section
/-! On every quotient, both equations of DR (2.20)–(2.21) are equations
in the quotient bracket and differential alone. The reductions have no
dependence on a lift of the time polynomial. -/


def conv (x : coeffSpace P j M p) (y : coeffSpace P j M q) (n : ℕ) :
    Pos P j M (p+q) :=
  ∑ i ∈ range (n+1), B P j M p q (coeff x i) (coeff y (n-i))

def row (x : Poly P j M p m) (y : Poly P j M q m) (n : ℕ) :
    Trunc P j M (p+q) m :=
  ∑ i ∈ range (n+1), b P j M p q m (x i) (y (n-i))

variable [CharZero k]

omit [CharZero k] in
theorem conv_val (x : coeffSpace P j M p) (y : coeffSpace P j M q) (n : ℕ) :
    (conv x y n).val = convBr P j p q x.val y.val n := by
  rw [conv,convBr,Submodule.coe_sum]
  apply sum_congr rfl
  intro i _
  exact B_val _ _

omit [CharZero k] in
theorem cut_conv (x : coeffSpace P j M p) (y : coeffSpace P j M q) (n m : ℕ) :
    cut P j M (p+q) m (conv x y n) = row (polyAt P x m) (polyAt P y m) n := by
  rw [conv,map_sum]
  rfl

def curve (x : coeffSpace P j M 1) (n : ℕ) : Pos P j M 2 :=
  D P j M 1 (coeff x n) + (2:k)⁻¹ • conv x x n

def rate (x : coeffSpace P j M 1) (y : coeffSpace P j M 0) (n : ℕ) : Pos P j M 1 :=
  @HAdd.hAdd ↥(Pos P j M 1) ↥(Pos P j M 1) ↥(Pos P j M 1) _ (D P j M 0 (coeff y n)) (conv x y n)

def curveAt (x : Poly P j M 1 m) (n : ℕ) : Trunc P j M 2 m :=
  d P j M 1 m (x n) + (2:k)⁻¹ • row x x n

def rateAt (x : Poly P j M 1 m) (y : Poly P j M 0 m) (n : ℕ) : Trunc P j M 1 m :=
  let t := row x y n
  @HAdd.hAdd (Trunc P j M 1 m) (Trunc P j M 1 m) (Trunc P j M 1 m) _ (d P j M 0 m (y n)) t

theorem cut_curve (x : coeffSpace P j M 1) (n m : ℕ) :
    cut P j M 2 m (curve x n) = curveAt (polyAt P x m) n := by
  rw [curve,map_add,map_smul,curveAt,← cut_conv]
  rfl

theorem cut_rate (x : coeffSpace P j M 1) (y : coeffSpace P j M 0) (n m : ℕ) :
    cut P j M 1 m (rate x y n) = rateAt (polyAt P x m) (polyAt P y m) n := by
  rw [rate,map_add,rateAt,← cut_conv]
  rfl

theorem curvature_iff (x : coeffSpace P j M 1) (n : ℕ) :
    dAt P j 1 (x.val n) + (2:k)⁻¹ • convBr P j 1 1 x.val x.val n = 0 ↔
    ∀ m, curveAt (polyAt P x m) n = 0 := by
  simp only [← cut_curve,← sep_zero,curve,Submodule.coe_add,Submodule.coe_smul_of_tower,
    conv_val]
  rfl

theorem evolution_iff (x : coeffSpace P j M 1) (y : coeffSpace P j M 0) (n : ℕ) :
    ((n:k)+1) • x.val (n+1) = dAt P j 0 (y.val n) + convBr P j 1 0 x.val y.val n ↔
    ∀ m, ((n:k)+1) • polyAt P x m (n+1) = rateAt (polyAt P x m) (polyAt P y m) n := by
  have h := sep (((n:k)+1) • coeff x (n+1)) (rate x y n)
  simp only [rate,Submodule.coe_add,Submodule.coe_smul_of_tower,conv_val,map_smul] at h
  simp only [← cut_rate]
  exact h

#print axioms conv_val
#print axioms cut_conv
#print axioms cut_curve
#print axioms cut_rate
#print axioms curvature_iff
#print axioms evolution_iff
end

section
/-! A target one-simplex is exactly a *compatible family* of solutions
on the genuine polynomial quotients. Existence is not interchanged with
an inverse limit. The vertices are the given elements, not replacements
defined only on associated graded pieces. -/

variable [CharZero k] (G F : Pos P j M 1)

structure At (m : ℕ) (x : Poly P j M 1 m) (y : Poly P j M 0 m) : Prop where
  zero : x 0 = cut P j M 1 m G
  one : sumTerms x = cut P j M 1 m F
  curvature : ∀ n, curveAt x n = 0
  evolution : ∀ n : ℕ, ((n:k)+1) • x (n+1) = rateAt x y n

theorem interval_iff (x : coeffSpace P j M 1) (y : coeffSpace P j M 0) :
    MCInterval P j M G.val F.val x.val y.val ↔
      ∀ m, At G F m (polyAt P x m) (polyAt P y m) := by
  constructor
  · intro h m
    exact ⟨(initial_iff x G).mp h.start m,(final_iff x F).mp h.finish m,
      fun n => (curvature_iff x n).mp (h.curvature n) m,
      fun n => (evolution_iff x y n).mp (h.evolution n) m⟩
  intro h
  exact ⟨x.property,y.property,(initial_iff x G).mpr (fun m => (h m).zero),
    (final_iff x F).mpr (fun m => (h m).one),
    fun n => (curvature_iff x n).mpr (fun m => (h m).curvature n),
    fun n => (evolution_iff x y n).mpr (fun m => (h m).evolution n)⟩

theorem simplex :
    (∃ a b, MCInterval P j M G.val F.val a b) ↔
      ∃ x : compatiblePolys P j M 1, ∃ y : compatiblePolys P j M 0,
        ∀ m, At G F m (x.val m) (y.val m) := by
  constructor
  · rintro ⟨a,b,h⟩
    let x : coeffSpace P j M 1 := ⟨a,h.alpha⟩
    let y : coeffSpace P j M 0 := ⟨b,h.beta⟩
    exact ⟨toPolys P j M 1 x,toPolys P j M 0 y,(interval_iff G F x y).mp h⟩
  rintro ⟨x,y,h⟩
  obtain ⟨a,rfl⟩ := poly_surjective P x
  obtain ⟨b,rfl⟩ := poly_surjective P y
  exact ⟨a.val,b.val,(interval_iff G F a b).mpr h⟩

#print axioms interval_iff
#print axioms simplex
end

section
/-! Both endpoint MC equations follow from the compatible polynomial
paths alone. Time-one evaluates an entire finite convolution at each
cut; no simultaneous finite degree bound over all cuts is required. -/


theorem sums_large (x : Poly P j M p m) (a : ℕ)
    (h : ∀ i ∈ x.support, i < a) :
    sumTerms x = ∑ i ∈ range a, x i := by
  apply Finset.sum_subset
  · exact fun i hi => mem_range.mpr (h i hi)
  exact fun _ _ hn => Finsupp.notMem_support_iff.mp hn

theorem convolution_sum (x : Poly P j M p m) (a : ℕ)
    (h : ∀ i ∈ x.support, i < a) :
    b P j M p p m (sumTerms x) (sumTerms x) =
      ∑ n ∈ range (a+a), row x x n := by
  let v : ℕ × ℕ → Trunc P j M (p+p) m := fun t => b P j M p p m (x t.1) (x t.2)
  have ht : ∀ t : ℕ × ℕ, a ≤ t.1 ∨ a ≤ t.2 → v t = 0 := by
    have z : ∀ i, a ≤ i → x i = 0 := fun i hi =>
      Finsupp.notMem_support_iff.mp (fun e => (Nat.not_lt.mpr hi) (h i e))
    intro t ht
    unfold v
    rcases ht with e|e
    · rw [z _ e,map_zero,LinearMap.zero_apply]
    rw [z _ e,map_zero]
  rw [sums_large x a h,map_sum (b P j M p p m),LinearMap.sum_apply]
  simp only [map_sum]
  rw [← show (∑ i ∈ range a, ∑ l ∈ range a, v (i,l)) =
      ∑ i ∈ range a, ∑ l ∈ range a, b P j M p p m (x i) (x l) from rfl,
    DiscChart.Weight.finite_square v a ht]
  exact Finset.sum_congr rfl (fun n _ => Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk v n)

variable [CharZero k]

def curv (x : Trunc P j M 1 m) : Trunc P j M 2 m :=
  d P j M 1 m x + (2:k)⁻¹ • b P j M 1 1 m x x

theorem curv_zero (x : Poly P j M 1 m) :
    curv (x 0) = curveAt x 0 := by
  simp [curv,curveAt,row]

theorem curv_one (x : Poly P j M 1 m) (h : ∀ n, curveAt x n = 0) :
    curv (sumTerms x) = 0 := by
  let a := x.support.sup id + 1
  have hx : ∀ i ∈ x.support, i < a :=
    fun _ hi => Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)
  have hy : ∀ i ∈ x.support, i < a+a := fun i hi => (hx i hi).trans_le (Nat.le_add_right _ _)
  rw [curv,convolution_sum x a hx,sums_large x (a+a) hy,map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun n _ => h n)

theorem vertex_iff (x : Pos P j M 1) :
    MC P j M x.val ↔ ∀ m, curv (cut P j M 1 m x) = 0 := by
  let y : Pos P j M 2 := D P j M 1 x + (2:k)⁻¹ • B P j M 1 1 x x
  have h : curvature P j x.val = y.val := by
    rw [curvature,← B_val x x]
    rfl
  rw [MC,and_iff_right x.property,h,sep_zero]
  simp only [y,map_add,map_smul,curv,cut_b,cut_d]
  rfl

theorem endpoints {G F : Pos P j M 1} {x : compatiblePolys P j M 1}
    {y : compatiblePolys P j M 0} (h : ∀ m, At G F m (x.val m) (y.val m)) :
    MC P j M G.val ∧ MC P j M F.val := by
  constructor
  · apply (vertex_iff G).mpr
    intro m
    rw [← (h m).zero,curv_zero]
    exact (h m).curvature 0
  apply (vertex_iff F).mpr
  intro m
  rw [← (h m).one]
  exact curv_one _ (h m).curvature

#print axioms convolution_sum
#print axioms curv_one
#print axioms vertex_iff
#print axioms endpoints
end

section
/-! Exact equality of the relation used in the target component
quotient with the relation generated by compatible finite polynomials. -/

variable [CharZero k] {G F : Arrays P}

def Family (P : Palette k I) (j : Side) (M : ℤ) (G F : Arrays P) : Prop :=
  ∃ (hG : G ∈ Pos P j M 1) (hF : F ∈ Pos P j M 1),
    ∃ x : compatiblePolys P j M 1, ∃ y : compatiblePolys P j M 0,
      ∀ m, At ⟨G,hG⟩ ⟨F,hF⟩ m (x.val m) (y.val m)

theorem family_iff : Family P j M G F ↔ ∃ a b, MCInterval P j M G F a b := by
  constructor
  · rintro ⟨hG,hF,x,y,h⟩
    exact (simplex (P:=P) (j:=j) (M:=M) ⟨G,hG⟩ ⟨F,hF⟩).mpr ⟨x,y,h⟩
  rintro ⟨a,b,h⟩
  have hG : G ∈ Pos P j M 1 := by rw [← h.start]; exact h.alpha.pos 0
  have hF : F ∈ Pos P j M 1 := by
    obtain ⟨v,hv,e⟩ := reaches_exists P h.alpha
    rw [← reaches_unique P e h.finish]
    exact hv
  exact ⟨hG,hF,(simplex (P:=P) (j:=j) (M:=M) ⟨G,hG⟩ ⟨F,hF⟩).mp ⟨a,b,h⟩⟩

theorem edge_iff : Edge P j M G F ↔ Family P j M G F := by
  constructor
  · exact fun e => family_iff.mpr e.2.2
  rintro h
  have H := family_iff.mp h
  obtain ⟨hG,hF,x,y,e⟩ := h
  have e' := endpoints (G:=⟨G,hG⟩) (F:=⟨F,hF⟩) (x:=x) (y:=y) e
  exact ⟨e'.1,e'.2,H⟩

theorem interval_vertices {a b : ℕ → Arrays P} (h : MCInterval P j M G F a b) :
    MC P j M G ∧ MC P j M F := by
  have e := edge_iff.mpr (family_iff.mpr ⟨_,_,h⟩)
  exact ⟨e.1,e.2.1⟩

theorem relation_eq (P : Palette k I) (j : Side) (M : ℤ) :
    Edge P j M = Family P j M :=
  funext fun _ => funext fun _ => propext edge_iff

theorem joined_iff (P : Palette k I) (j : Side) (M : ℤ) (G F : Arrays P) :
    Joined P j M G F ↔
      MC P j M G ∧ MC P j M F ∧ Relation.EqvGen (Family P j M) G F := by
  rw [Joined,relation_eq]

#print axioms family_iff
#print axioms edge_iff
#print axioms interval_vertices
#print axioms relation_eq
#print axioms joined_iff
end
end IntervalQuotient
end Prism
end Taylor
end HigherReconstruction.OddRoof
end

noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.Shell
open Finset
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient (bilinear bilinear_apply)
variable {k I : Type} [Field k] [DecidableEq I] {W : ℕ} {p q : ℤ} {m : ℕ}
set_option maxHeartbeats 1400000

section
/-! Descend the actual Schouten bracket via the quotient universal property;
the finite window is not identified definitionally with that quotient. -/


section
variable {X Y Z U V T : Type}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
  {A : Submodule k X} {C : Submodule k Y} {D : Submodule k Z}
  {px : X →ₗ[k] U} {py : Y →ₗ[k] V} {pz : Z →ₗ[k] T}
  (e : IsQuotient A px) (f : IsQuotient C py) (g : IsQuotient D pz)
  (L : X →ₗ[k] Y →ₗ[k] Z)
  (h₁ : ∀ x ∈ A, ∀ y, L x y ∈ D) (h₂ : ∀ x y, y ∈ C → L x y ∈ D)

def transport (u : U) (v : V) : T :=
  g.choose (bilinear A C D L h₁ h₂ (e.choose.symm u) (f.choose.symm v))

theorem transport_apply (x : X) (y : Y) : transport e f g L h₁ h₂ (px x) (py y) = pz (L x y) := by
  rw [transport,← e.choose_spec x,← f.choose_spec y,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,bilinear_apply,g.choose_spec]
end

variable [Fintype I] (o : Labels I)

def B (k : Type) [Field k] (W : ℕ) (p q : ℤ) :
    Pos k I W p →ₗ[k] Pos k I W q →ₗ[k] Pos k I W (p+q) where
  toFun x := (((br o p q x.val).comp (Pos k I W q).subtype).codRestrict _ (by
    intro y
    exact space_mono (show 1 ≤ (1:ℤ)+1 by decide) (bracket_space o x.property y.property)))
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (congrArg (fun f : Module.End k (Poly k I) => f z.val)
      (map_add (br o p q) x.val y.val))
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (congrArg (fun f : Module.End k (Poly k I) => f z.val)
      (map_smul (br o p q) c x.val))

theorem B_val (x : Pos k I W p) (y : Pos k I W q) :
    (B o k W p q x y).val = br o p q x.val y.val := rfl

def b (x : Trunc k I W p m) (y : Trunc k I W q m) : Trunc k I W (p+q) m :=
  transport (window_quotient (k:=k) (I:=I) (W:=W) (d:=p) (m:=m))
    (window_quotient (k:=k) (I:=I) (W:=W) (d:=q) (m:=m))
    (window_quotient (k:=k) (I:=I) (W:=W) (d:=p+q) (m:=m))
    (B o k W p q) (by
    intro x hx y
    change x.val ∈ space k I W p ((m:ℤ)+1) at hx
    exact space_mono (show (m:ℤ)+1 ≤ (m:ℤ)+1+1 by omega) (bracket_space o hx y.property)) (by
    intro x y hy
    change y.val ∈ space k I W q ((m:ℤ)+1) at hy
    exact space_mono (show (m:ℤ)+1 ≤ 1+((m:ℤ)+1) by omega) (bracket_space o x.property hy)) x y

theorem cut_b (x : Pos k I W p) (y : Pos k I W q) (m : ℕ) :
    b o (window k I W p m x) (window k I W q m y) =
      window k I W (p+q) m (B o k W p q x y) := by
  unfold b
  rw [transport_apply]

#print axioms transport_apply
#print axioms B_val
#print axioms cut_b
end

section
/-! Polynomial at each finite weight, with no a priori uniform time cutoff. -/


def coeff (x : coeffSpace k I W p) (n : ℕ) : Pos k I W p :=
  ⟨x.val n,(show Stream W p x.val from x.property).pos n⟩

theorem sep (x y : Pos k I W p) :
    x.val = y.val ↔ ∀ m, window k I W p m x = window k I W p m y := by
  constructor
  · intro h
    rw [show x = y from Subtype.ext h]
    exact fun _ => rfl
  intro h
  exact congrArg Subtype.val (toLimit_injective (Subtype.ext (funext h)))

theorem sep_zero (x : Pos k I W p) :
    x.val = 0 ↔ ∀ m, window k I W p m x = 0 := by
  simpa only [Submodule.coe_zero,map_zero] using sep x 0

theorem initial (x : coeffSpace k I W p) (G : Pos k I W p) :
    x.val 0 = G.val ↔ ∀ m, polyAt x m 0 = window k I W p m G :=
  sep (coeff x 0) G

variable [Fintype I] (o : Labels I)

def conv (x : coeffSpace k I W p) (y : coeffSpace k I W q) (n : ℕ) : Pos k I W (p+q) :=
  ∑ u ∈ antidiagonal n, B o k W p q (coeff x u.2) (coeff y u.1)

def row (x : Terms k I W p m) (y : Terms k I W q m) (n : ℕ) : Trunc k I W (p+q) m :=
  ∑ u ∈ antidiagonal n, b o (x u.2) (y u.1)

theorem conv_val (x : coeffSpace k I W p) (y : coeffSpace k I W q) (n : ℕ) :
    (conv o x y n).val = ∑ u ∈ antidiagonal n, br o p q (x.val u.2) (y.val u.1) := by
  rw [conv,Submodule.coe_sum]
  rfl

theorem cut_conv (x : coeffSpace k I W p) (y : coeffSpace k I W q) (n m : ℕ) :
    window k I W (p+q) m (conv o x y n) = row o (polyAt x m) (polyAt y m) n := by
  rw [conv,map_sum]
  exact Finset.sum_congr rfl (fun u _ => (cut_b o (coeff x u.2) (coeff y u.1) m).symm)

theorem curvature_iff (x : coeffSpace k I W 1) (n : ℕ) :
    (2:k)⁻¹ • (∑ u ∈ antidiagonal n, br o 1 1 (x.val u.2) (x.val u.1)) = 0 ↔
    ∀ m, (2:k)⁻¹ • row o (polyAt x m) (polyAt x m) n = 0 := by
  have h := sep_zero ((2:k)⁻¹ • conv o x x n)
  simp only [Submodule.coe_smul_of_tower,conv_val,map_smul,cut_conv] at h
  exact h

theorem evolution_iff (x : coeffSpace k I W 1) (y : coeffSpace k I W 0) (n : ℕ) :
    ((n+1:ℕ):k) • x.val (n+1) =
      (∑ u ∈ antidiagonal n, br o 1 0 (x.val u.2) (y.val u.1)) ↔
    ∀ m, ((n+1:ℕ):k) • polyAt x m (n+1) = row o (polyAt x m) (polyAt y m) n := by
  have h := sep (((n+1:ℕ):k) • coeff x (n+1)) (conv o x y n)
  simp only [Submodule.coe_smul_of_tower,conv_val,map_smul] at h
  simp only [← cut_conv]
  exact h

#print axioms sep
#print axioms initial
#print axioms cut_conv
#print axioms curvature_iff
#print axioms evolution_iff
end

section
/-! Source simplices as genuine compatible finite quotient solutions.
Their connectedness relation is generated at the limit, not levelwise. -/


variable [Fintype I] (o : Labels I)

structure At (G F : Pos k I W 1) (m : ℕ) (x : Terms k I W 1 m) (y : Terms k I W 0 m) : Prop where
  zero : x 0 = window k I W 1 m G
  one : window k I W 1 m F = sumTerms x
  curvature : ∀ n, (2:k)⁻¹ • row o x x n = 0
  evolution : ∀ n : ℕ, ((n+1:ℕ):k) • x (n+1) = row o x y n

def Family (W : ℕ) (G F : Poly k I) : Prop :=
  ∃ (hG : G ∈ Pos k I W 1) (hF : F ∈ Pos k I W 1),
    ∃ x : compatiblePolys k I W 1, ∃ y : compatiblePolys k I W 0,
      ∀ m, At o ⟨G,hG⟩ ⟨F,hF⟩ m (x.val m) (y.val m)

variable [CharZero k] {G F : Poly k I}

theorem vertex_iff (G : Pos k I W 1) :
    Point o W G.val ↔
      ∀ m, (2:k)⁻¹ • b o (window k I W 1 m G) (window k I W 1 m G) = 0 := by
  rw [point_iff,and_iff_right G.property]
  have h := sep_zero ((2:k)⁻¹ • B o k W 1 1 G G)
  simp only [Submodule.coe_smul_of_tower,B_val,map_smul,← cut_b] at h
  exact h

theorem family_iff : Nonempty (Step o W G F) ↔ Family o W G F := by
  constructor
  · rintro ⟨r⟩
    have hG := ((point_iff o G).mp r.start).1
    have hF := ((point_iff o F).mp r.finish).1
    obtain ⟨a,b,ha,hb,ha₀,ha₁,hc,he⟩ := (step_iff o).mp ⟨r⟩
    let x : coeffSpace k I W 1 := ⟨a,stream_iff.mpr ha⟩
    let y : coeffSpace k I W 0 := ⟨b,stream_iff.mpr hb⟩
    refine ⟨hG,hF,toPolys k I W 1 x,toPolys k I W 0 y,fun m => ?_⟩
    exact ⟨(initial x ⟨G,hG⟩).mp ha₀ m,(endpoint_quotients x ⟨F,hF⟩).mp ha₁ m,
      fun n => (curvature_iff o x n).mp (hc n) m,
      fun n => (evolution_iff o x y n).mp (he n) m⟩
  rintro ⟨hG,hF,x,y,h⟩
  obtain ⟨a,rfl⟩ := poly_surjective x
  obtain ⟨b,rfl⟩ := poly_surjective y
  exact (step_iff o).mpr ⟨a.val,b.val,stream_iff.mp a.property,stream_iff.mp b.property,
    (initial a ⟨G,hG⟩).mpr (fun m => (h m).zero),
    (endpoint_quotients a ⟨F,hF⟩).mpr (fun m => (h m).one),
    fun n => (curvature_iff o a n).mpr (fun m => (h m).curvature n),
    fun n => (evolution_iff o a b n).mpr (fun m => (h m).evolution n)⟩

theorem endpoints (h : Family o W G F) : Point o W G ∧ Point o W F := by
  obtain ⟨r⟩ := (family_iff o).mpr h
  exact ⟨r.start,r.finish⟩

theorem relation_eq (k : Type) [Field k] [CharZero k] (W : ℕ) :
    (fun G F : Poly k I => Nonempty (Step o W G F)) = Family o W :=
  funext fun _ => funext fun _ => propext (family_iff o)

theorem connected_iff (W : ℕ) (G F : Poly k I) :
    Connected o W G F ↔ Relation.EqvGen (Family o W) G F := by
  rw [Connected,relation_eq o k]

#print axioms vertex_iff
#print axioms family_iff
#print axioms endpoints
#print axioms relation_eq
#print axioms connected_iff
end
end HigherReconstruction.OddRoof.DiscChart.Weight.Shell
end

/-! Literal component comparison. The compatible polynomial families are
taken before connected components; no commuting π₀ with inverse limits. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
open HigherReconstruction.DiagonalTower (Cochain Chain Quasi)
variable {M r s p q : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

namespace Shift
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2800000

variable {A : Star.Analytic K k}

theorem weighted_class (x y : Left o W k) :
    Quotient.mk (sourceEq o W k) x = Quotient.mk _ y ↔
    Relation.EqvGen (Weight.Shell.Family o W) x.val y.val :=
  (component_iff x y).trans (Weight.Shell.connected_iff o W x.val y.val)

theorem array_class (x y : Right P W) :
    Quotient.mk (targetEq P W) x = Quotient.mk _ y ↔
    Relation.EqvGen (IntervalQuotient.Family P .even (W:ℤ)) x.val y.val := by
  rw [← IntervalQuotient.relation_eq]
  constructor
  · exact Quotient.exact
  intro h
  apply Quotient.sound
  exact h

theorem taylor_windows (T : Series P W) (dr : DR22 P o W) (hs : Swap T) (h : Core T o)
    (qT : Every T) (a b : Left o W k) (x y : Arrays P)
    (hx : evaluation T a.val x) (hy : evaluation T b.val y) :
    Relation.EqvGen (Weight.Shell.Family o W) a.val b.val ↔
    Relation.EqvGen (IntervalQuotient.Family P .even (W:ℤ)) x y := by
  obtain ⟨e,he⟩ := induced T dr hs h qT
  obtain ⟨px,hax⟩ := he a x hx
  obtain ⟨py,hby⟩ := he b y hy
  rw [← weighted_class a b,← e.injective.eq_iff,hax,hby]
  exact array_class ⟨x,px⟩ ⟨y,py⟩

theorem strict_windows (D : DRData P j l M R) (dr : DRComponentInput k I)
    {x y : Arrays P} (hx : MC P j M x) (hy : MC P j M y) :
    Relation.EqvGen (IntervalQuotient.Family P j M) x y ↔
      Relation.EqvGen (IntervalQuotient.Family P l M) (R x) (R y) := by
  have h := strict_components D dr hx hy
  rwa [IntervalQuotient.joined_iff,IntervalQuotient.joined_iff,and_iff_right hx,
    and_iff_right hy,and_iff_right (map_MC P D hx),and_iff_right (map_MC P D hy)] at h

theorem selected_windows (s : Seven (augment (Configuration.raw A o P)) o)
    (dr : DR22 P o W) (strictDR : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Relation.EqvGen (IntervalQuotient.Family P .odd (W:ℤ))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
      Relation.EqvGen (Weight.Shell.Family o W) (Weight.source f) (Weight.source g) := by
  have h := selected_components s dr strictDR large hf hg
  have x := (diagram P _ large (selected_square s large hf)).2.1
  have y := (diagram P _ large (selected_square s large hg)).2.1
  rwa [IntervalQuotient.joined_iff,and_iff_right x,and_iff_right y,
    Weight.Shell.connected_iff] at h

theorem contact_from_windows {J : Type} [Fintype J] [DecidableEq J]
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (s : Seven (augment (Configuration.raw A o P)) o)
    (dr : DR22 P o W) (strictDR : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hh : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Relation.EqvGen (IntervalQuotient.Family P .odd (W:ℤ))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual (normalized L h)))) :
    Polar.Contact f h :=
  manuscript_contact L (o:=o) (W:=W) (by omega)
    ((Weight.Shell.connected_iff o W _ _).mpr ((selected_windows s dr strictDR large hf (normalized_order L hh)).mp path))

#print axioms weighted_class
#print axioms array_class
#print axioms taylor_windows
#print axioms strict_windows
#print axioms selected_windows
#print axioms contact_from_windows
end Shift
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end

