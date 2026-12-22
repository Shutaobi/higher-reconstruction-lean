import HigherReconstruction.HRFormsBlock
import HigherReconstruction.HRFormsPermutation
import HigherReconstruction.OddRoofSymSplit
import HigherReconstruction.OddRoofVertexDivide
import HigherReconstruction.HRFormsCutOps

/-! ## Core -/
/-! The projected signed Taylor equation on interlaced pure tensors.
Both source and target compositions are represented with their block
crossings before reverting to the original incoming and outgoing sums.
The de Rham contributions are included, not set to zero. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open scoped TensorProduct
variable {k : Type} [Field k] {r n : ℕ}
variable {B : Type} [AddCommGroup B] [Module k B]
set_option maxHeartbeats 1200000

def scaled (p e : Fin r → ℤ) (a : Fin r → Forms k n) : B →ₗ[k] B ⊗[k] Forms k n :=
  χ k (crossing p e) • ((TensorProduct.mk k B (Forms k n)).flip (List.ofFn a).prod)

theorem scaled_at (p e : Fin r → ℤ) (a : Fin r → Forms k n) (z : B) :
    scaled p e a z = atom p e z a := rfl

def composed (C : Degrees → Degrees → ℤ) (p e : Fin r → ℤ)
    (a : Fin r → Forms k n) (s : Finset (Fin r)) (z : B) : B ⊗[k] Forms k n :=
  let π := unshuffle s
  let pe := profile (p ∘ π) (e ∘ π)
  let forms := List.ofFn (a ∘ π)
  χ k (inversions (p+e) π) • χ k (C (pe.take s.card) (pe.drop s.card)) •
    (z ⊗ₜ[k] ((forms.take s.card).prod * (forms.drop s.card).prod))

theorem composed_at (C : Degrees → Degrees → ℤ) (hc : ∀ l t, C l t = block (l++t))
    (p e : Fin r → ℤ) (a : Fin r → Forms k n) (ha : ∀ i, Hom (e i) (a i))
    (s : Finset (Fin r)) (z : B) :
    composed C p e a s z = scaled p e a (χ k (inversions p (unshuffle s)) • z) := by
  dsimp only [composed]
  rw [hc,List.take_append_drop,block_crossing,← List.prod_append,List.take_append_drop,
    ← mul_smul,← crossing_sign,scaled_at,atom,prod_perm a e ha (unshuffle s),
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← mul_smul,← mul_smul]

#print axioms composed_at
end HigherReconstruction.HRForms

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Grid.Sym
open scoped TensorProduct
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W r n : ℕ}

def Projected (T : Series P W) (o : Weight.Labels I) (x : Fin r → Letter k I)
    (e : Fin r → ℤ) (a : Fin r → Forms k n) : Prop :=
  let p := fun i => (x i).1
  let L := List.ofFn x
  let u := eval T L
  HRForms.atom p e (dAt P .even (D L+1) u) a +
    (2:k)⁻¹ • (∑ s : Finset (Fin r), composed outgoingCross p e a s
      (Shift.post T (part x s) (part x sᶜ))) +
    vertical k n (Arrays P) (∑ i, p i) (HRForms.atom p e u a) =
    (∑ s : Finset (Fin r), composed incomingCross p e a s
      (Shift.pre T o (part x s) (part x sᶜ))) +
      ∑ i, Weight.χ k (HRForms.pre (p+e) i + p i) •
        HRForms.atom p (bump e i) u (replaceD a i)

theorem projected (T : Series P W) (o : Weight.Labels I) (hc : Core T o)
    (x : Fin r → Letter k I) (hx : admissible W (List.ofFn x))
    (e : Fin r → ℤ) (a : Fin r → Forms k n) (ha : ∀ i, Hom (e i) (a i)) :
    Projected T o x e a := by
  let p := fun i => (x i).1
  have h := hc x hx
  unfold identityAt at h
  have q := congrArg (scaled p e a) h
  simp only [map_add,map_smul,map_sum] at q
  have he (s : Finset (Fin r)) : Weight.χ k (inversions (fun i => (x i).1) (unshuffle s)) = Shift.sign x s :=
    by rw [inversion_split]; rfl
  dsimp only [Projected]
  apply congrArg₂ (· + ·)
  · simp only [composed_at outgoingCross outgoing_exact _ _ _ ha,
      composed_at incomingCross incoming_exact _ _ _ ha,he,map_smul]
    exact q
  · simpa only [add_zero,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul] using
      atom_d p e 0 (eval T (List.ofFn x)) a ha

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

theorem selected_projected (s : Seven (augment (Configuration.raw A o P)) o)
    (x : Fin r → Letter k I) (hx : admissible W (List.ofFn x))
    (e : Fin r → ℤ) (a : Fin r → Forms k n) (ha : ∀ i, Hom (e i) (a i)) :
    Projected ((Cubic.selected A o P).flow hw) o x e a :=
  projected _ _ ((dg_iff _ _).mpr (selected_dg A o P hw s)).2 x hx e a ha

#print axioms projected
#print axioms selected_projected
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## WordFold -/
/-! Fixed-unshuffle reindexing for the finite expansion of a total-zero
input. Every split contributes the independent double sum; in the
incoming term only two-element blocks survive. -/
noncomputable section
namespace HigherReconstruction.HRForms.WordSum
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open Finset
variable {J V : Type} [Fintype J] [AddCommMonoid V] {r : ℕ}
set_option maxHeartbeats 500000

def appendEq (J : Type) (a b : ℕ) :
    (Fin a → J) × (Fin b → J) ≃ (Fin (a+b) → J) where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun i => x (Fin.castAdd b i),fun i => x (Fin.natAdd a i))
  left_inv x := by ext i <;> simp
  right_inv x := by
    funext i
    cases i using Fin.addCases <;> simp

theorem append_sum (F : List J → List J → V) (a b : ℕ) :
    (∑ x : Fin (a+b) → J, F ((List.ofFn x).take a) ((List.ofFn x).drop a)) =
      ∑ u : Fin a → J, ∑ v : Fin b → J, F (List.ofFn u) (List.ofFn v) := by
  rw [← Equiv.sum_comp (appendEq J a b),Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h : List.ofFn (appendEq J a b (u,v)) = List.ofFn u ++ List.ofFn v := by
    change List.ofFn (Fin.append u v) = _
    rw [List.ofFn_add]
    simp
  rw [h]
  simp

theorem split_sum (F : List J → List J → V) (s : Finset (Fin r)) :
    (∑ x : Fin r → J, F ((Probe.order s).map x) ((Probe.order sᶜ).map x)) =
    ∑ u : Fin s.card → J, ∑ v : Fin (r-s.card) → J, F (List.ofFn u) (List.ofFn v) := by
  have hs : s.card ≤ r := by simpa using card_le_univ s
  have h (a b R : ℕ) (e : a+b=R) (π : Equiv.Perm (Fin R)) :
      (∑ x : Fin R → J, F ((List.ofFn (x ∘ π)).take a) ((List.ofFn (x ∘ π)).drop a)) =
        ∑ u : Fin a → J, ∑ v : Fin b → J, F (List.ofFn u) (List.ofFn v) := by
    subst R
    rw [← append_sum]
    exact Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl J)) _ _ (fun _ => rfl)
  simpa only [take_unshuffle,drop_unshuffle] using
    h s.card (r-s.card) r (by omega) (unshuffle s)

theorem pair_count (r : ℕ) (z : V) :
    (∑ s : Finset (Fin r), if s.card = 2 then z else 0) = r.choose 2 • z := by
  rw [Vertex.count r (fun a => if a = 2 then z else 0)]
  by_cases h : 2 ≤ r
  · rw [sum_eq_single_of_mem 2 (mem_range.mpr (by omega))]
    · simp
    intro i _ hi
    simp [hi]
  rw [Nat.choose_eq_zero_of_lt (by omega),zero_smul]
  exact sum_eq_zero fun i hi => by simp [show i ≠ 2 by have := mem_range.mp hi; omega]

theorem split_cons (F : J → (Fin r → J) → V) :
    (∑ x : Fin (r+1) → J, F (x 0) (fun i => x i.succ)) =
      ∑ a : J, ∑ u : Fin r → J, F a u := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => J)),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
  change F (Fin.cons (α:=fun _ : Fin (r+1) => J) a u 0) (fun i => Fin.cons (α:=fun _ : Fin (r+1) => J) a u i.succ) = F a u
  simp

#print axioms append_sum
#print axioms split_sum
#print axioms pair_count
#print axioms split_cons
end HigherReconstruction.HRForms.WordSum
end

/-! ## Sparse -/
/-! Exact support and value for a quadratic cut on two single exterior
degrees. The proof keeps the order of the factors and the complete
sign already present in rawBinary. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
variable {k : Type} [Field k] {m n f a b : ℕ} (A : Ops k)
set_option maxHeartbeats 640000

def put (m n a : ℕ) : A.ZL m n a →ₗ[k] A.AtZero m n :=
  LinearMap.single k (A.ZL m n) a

theorem put_hit (x : A.ZL m n a) : A.put m n a x a = x := Pi.single_eq_same _ _
theorem put_miss (x : A.ZL m n a) (h : b ≠ a) : A.put m n a x b = 0 :=
  Pi.single_eq_of_ne h _

theorem pair_miss (i : Fin (f+1)) (x : A.ZL m n a) (y : A.ZL m n b)
    (h : i.val ≠ a ∨ f-i.val ≠ b) :
    A.pairCut m n f i (A.put m n a x) (A.put m n b y) = 0 := by
  simp only [pairCut,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply]
  rcases h with h|h
  · have e : A.coord m n i.val (A.put m n a x) = 0 := A.put_miss x h
    rw [e,map_zero,LinearMap.zero_apply,map_zero]
  · have e : A.coord m n (f-i.val) (A.put m n b y) = 0 := A.put_miss y h
    rw [e,map_zero,map_zero]

theorem quadratic_miss (x : A.ZL m n a) (y : A.ZL m n b) (h : a+b ≠ f) :
    A.quadraticCut m n f (A.put m n a x) (A.put m n b y) = 0 := by
  simp only [quadraticCut,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => A.pair_miss i x y (by omega)

theorem pair_hit (i : Fin (f+1)) (x : A.ZL m n a) (y : A.ZL m n b)
    (h : i.val=a) (g : f-i.val=b) :
    A.pairCut m n f i (A.put m n a x) (A.put m n b y) =
      A.regrade m n (show (-(a:ℤ)+1)+(-(b:ℤ)+1)= -(f:ℤ)+1+1 by omega)
        (rawBinary n (-(b:ℤ)) a (A.B (-(a:ℤ)) (-(b:ℤ)) m) x y) := by
  subst a
  subst b
  have e : A.coord m n i.val (A.put m n i.val x) = x := A.put_hit x
  have d : A.coord m n (f-i.val) (A.put m n (f-i.val) y) = y := A.put_hit y
  simp only [pairCut,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,e,d]

theorem quadratic_hit (x : A.ZL m n a) (y : A.ZL m n b) (h : a+b=f) :
    A.quadraticCut m n f (A.put m n a x) (A.put m n b y) =
      A.regrade m n (show (-(a:ℤ)+1)+(-(b:ℤ)+1)= -(f:ℤ)+1+1 by omega)
        (rawBinary n (-(b:ℤ)) a (A.B (-(a:ℤ)) (-(b:ℤ)) m) x y) := by
  let i : Fin (f+1) := ⟨a,by omega⟩
  simp only [quadraticCut,LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact A.pair_hit i x y rfl (by dsimp [i]; omega)
  · intro j _ hj
    exact A.pair_miss j x y (.inl (fun e => hj (Fin.ext e)))

#print axioms pair_miss
#print axioms pair_hit
#print axioms quadratic_miss
#print axioms quadratic_hit
end HigherReconstruction.HRForms.Ops
end
