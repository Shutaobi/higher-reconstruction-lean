import HigherReconstruction.D5Normalization
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Operations

/-!
# A division-free formula for the D₅ singular section

Source 3374–3392 and the section used at 4120–4143.
The root expressions and the completed-square identity are proved for
the actual family. No result on its singular locus is an axiom here.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Singular

open MvPowerSeries (C X)
open V
open Leading (Preserves)
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

def arcCore {A : Type*} [CommRing A] (η : K →+* A) (T : A) (a : ℤ) : A :=
  η (a : K) + η (8/(a : K))*T - η (36/(a : K)^3)*T^2 + η (1000/(3*(a : K)^5))*T^3

/-- All powers of t involved in q/t have already been factored. -/
def rootCore {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K)
    (a b d e f : ℤ) : A :=
  T^2*(arcCore η T a + η c*T^5*((arcCore η T b*arcCore η T d)*
    (arcCore η T e*arcCore η T f)))

theorem map_arcCore {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B)
    (η : K →+* A) (T : A) (a : ℤ) :
    F (arcCore η T a) = arcCore (F.comp η) (F T) a := by
  simp [arcCore]

theorem map_rootCore {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B)
    (η : K →+* A) (T : A) (c : K) (a b d e f : ℤ) :
    F (rootCore η T c a b d e f) = rootCore (F.comp η) (F T) c a b d e f := by
  simp [rootCore,map_arcCore]

def b1 {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :=
  rootCore η T c 1 (-1) 2 3 4
def b2 {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :=
  rootCore η T c (-1) 1 2 3 4
def b3 {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :=
  rootCore η T c 2 1 (-1) 3 4
def b4 {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :=
  rootCore η T c 3 1 (-1) 2 4
def b5 {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :=
  rootCore η T c 4 1 (-1) 2 3

def orderedRoots {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) : List A :=
  [b1 η T c,b2 η T c,b3 η T c,b4 η T c,b5 η T c]

theorem map_orderedRoots {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B)
    (η : K →+* A) (T : A) (c : K) :
    (orderedRoots η T c).map F = orderedRoots (F.comp η) (F T) c := by
  simp [orderedRoots,b1,b2,b3,b4,b5,map_rootCore]

theorem arcCore_neg_one [CharZero K] {A : Type*} [CommRing A] (η : K →+* A) (T : A) :
    arcCore η T (-1) = -arcCore η T 1 := by
  norm_num [arcCore,map_ofNat]
  ring

theorem b2_neg [CharZero K] {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :
    b2 η T c = -b1 η T c := by
  simp only [b1,b2,rootCore,arcCore_neg_one]
  ring

def isAlpha (a : ℤ) : Prop := a ∈ [1,-1,2,3,4]

theorem rs_arc [CharZero K] (a : ℤ) (ha : isAlpha a) :
    (rs 1 (arc a) : S K) = 𝕋^2*arcCore C 𝕋 a := arc_formula a ha

theorem direction_core [CharZero K] (b d e f : ℤ)
    (hb : isAlpha b) (hd : isAlpha d) (he : isAlpha e) (hf : isAlpha f) :
    (rs 4 (v (arc b) (arc d) (arc e) (arc f)) : S K) =
      𝕋^7*((arcCore C 𝕋 b*arcCore C 𝕋 d)*(arcCore C 𝕋 e*arcCore C 𝕋 f)) := by
  apply X_mul_injective t
  change 𝕋*rs 4 (v (arc b) (arc d) (arc e) (arc f)) =
    𝕋*(𝕋^7*((arcCore C 𝕋 b*arcCore C 𝕋 d)*(arcCore C 𝕋 e*arcCore C 𝕋 f)))
  rw [q_over_t,rs_arc b hb,rs_arc d hd,rs_arc e he,rs_arc f hf]
  ring

theorem root_eq_core [CharZero K] (c : K) (a b d e f : ℤ)
    (ha : isAlpha a) (hb : isAlpha b) (hd : isAlpha d) (he : isAlpha e) (hf : isAlpha f) :
    (approxAt c 1 (arc a, v (arc b) (arc d) (arc e) (arc f)) : S K) =
      rootCore C 𝕋 c a b d e f := by
  rw [xi_formula,rs_arc a ha,direction_core b d e f hb hd he hf,rootCore]
  ring

theorem roots_core [CharZero K] (c : K) : (roots c : List (S K)) = orderedRoots C 𝕋 c := by
  simp only [roots,cartan,List.map_cons,List.map_nil,orderedRoots,b1,b2,b3,b4,b5]
  have h1 : isAlpha 1 := by unfold isAlpha; decide
  have hm : isAlpha (-1) := by unfold isAlpha; decide
  have h2 : isAlpha 2 := by unfold isAlpha; decide
  have h3 : isAlpha 3 := by unfold isAlpha; decide
  have h4 : isAlpha 4 := by unfold isAlpha; decide
  simp only [root_eq_core,h1,hm,h2,h3,h4]

theorem F_at_zero [CharZero K] (c : K) : (F_c c 0 : S K) = -(P_c c)^2 := by
  simp only [F_c,P_c,roots_core,orderedRoots,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,zero_sub]
  ring

/-- Completed square without any localization. -/
theorem completed_square [CharZero K] (c : K) :
    𝕐*(H_c c : S K) = 𝕐*𝕏^2 + (𝕐*ℤz+P_c c)^2 + F_c c 𝕐 := by
  calc
    _ = 𝕐*𝕏^2 + (𝕐*ℤz+P_c c)^2 + (𝕐*G_c c 𝕐-(P_c c)^2) := by unfold H_c; rw [map_ofNat]; ring
    _ = _ := by rw [G_quotient,F_at_zero]; ring

theorem F_double_root [CharZero K] (c : K) :
    (F_c c 𝕐 : S K) = (𝕐-(b1 C 𝕋 c)^2)^2 *
      ((𝕐-(b3 C 𝕋 c)^2)*(𝕐-(b4 C 𝕋 c)^2)*(𝕐-(b5 C 𝕋 c)^2)) := by
  simp only [F_c,roots_core,orderedRoots,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,b2_neg]
  ring


abbrev O (K : Type*) := PowerSeries K
local notation "T₁" => (PowerSeries.X : O K)
local notation "C₁" => PowerSeries.C

theorem order_zero_of_const_ne {a : O K} (ha : PowerSeries.constantCoeff a ≠ 0) : a.order=0 := by
  apply le_antisymm _ (zero_le _)
  exact PowerSeries.order_le 0 (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])

theorem const_zero_of_order_eq_one {a : O K} (ha : a.order=1) : PowerSeries.constantCoeff a = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  apply PowerSeries.coeff_of_lt_order
  rw [ha]
  norm_num

theorem arcCore_const (T : O K) (a : ℤ) (hT : PowerSeries.constantCoeff T = 0) :
    PowerSeries.constantCoeff (arcCore C₁ T a) = (a : K) := by
  simp [arcCore,PowerSeries.constantCoeff_C,hT]

theorem rootCore_const_zero (T : O K) (c : K) (a b d e f : ℤ)
    (hT : PowerSeries.constantCoeff T = 0) :
    PowerSeries.constantCoeff (rootCore C₁ T c a b d e f) = 0 := by
  simp [rootCore,hT]

theorem rootCore_order_one (T : O K) (c : K) (a b d e f : ℤ)
    (hT : T.order=1) (ha : (a : K) ≠ 0) : (rootCore C₁ T c a b d e f).order = 2 := by
  have h0 := const_zero_of_order_eq_one hT
  have hh : PowerSeries.constantCoeff
      (arcCore C₁ T a + C₁ c*T^5*((arcCore C₁ T b*arcCore C₁ T d)*
        (arcCore C₁ T e*arcCore C₁ T f))) = (a : K) := by
    simp [arcCore_const,h0]
  have hz := order_zero_of_const_ne (by rwa [hh])
  simp only [rootCore,PowerSeries.order_mul,PowerSeries.order_pow,hT,hz,add_zero]
  norm_num

def sectionVars (c : K) : V → O K
  | t => T₁
  | y => (b1 C₁ T₁ c)^2
  | z => b3 C₁ T₁ c*b4 C₁ T₁ c*b5 C₁ T₁ c
  | x => 0

local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)

theorem section_canSubst (c : K) : MvPowerSeries.HasSubst (sectionVars c) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  change PowerSeries.constantCoeff (sectionVars c j) = 0
  cases j <;> simp [sectionVars,b1,b3,b4,b5,rootCore_const_zero,PowerSeries.constantCoeff_X]

/-- The genuine section into K[[t]], by substitution in complete rings. -/
def singSection (c : K) : S K →ₐ[K] O K :=
  MvPowerSeries.substAlgHom (section_canSubst c)

theorem singSection_X (c : K) (u : V) : singSection c (X u) = sectionVars c u :=
  MvPowerSeries.substAlgHom_X (section_canSubst c) u

theorem section_order_Y [CharZero K] (c : K) : (singSection c 𝕐).order = 4 := by
  rw [singSection_X,sectionVars,b1,PowerSeries.order_pow,
    rootCore_order_one _ _ _ _ _ _ _ PowerSeries.order_X (by norm_num)]
  norm_num

theorem section_order_Z [CharZero K] (c : K) : (singSection c ℤz).order = 6 := by
  have ht : (T₁ : O K).order=1 := PowerSeries.order_X
  rw [singSection_X,sectionVars,b3,b4,b5,PowerSeries.order_mul,PowerSeries.order_mul,
    rootCore_order_one _ _ _ _ _ _ _ ht (by norm_num),
    rootCore_order_one _ _ _ _ _ _ _ ht (by norm_num),
    rootCore_order_one _ _ _ _ _ _ _ ht (by norm_num)]
  norm_num

theorem ringHom_alg [CommRing A] [Algebra K A] (σ : S K →ₐ[K] A) :
    σ.toRingHom.comp C = algebraMap K A := by
  ext a; exact σ.commutes a

theorem map_actual_roots [CharZero K] [CommRing A] [Algebra K A] (σ : S K →ₐ[K] A) (c : K) :
    (roots c).map σ = orderedRoots (algebraMap K A) (σ 𝕋) c := by
  rw [roots_core]
  change (orderedRoots C 𝕋 c).map σ.toRingHom = _
  rw [map_orderedRoots,ringHom_alg]; rfl

theorem map_P_actual [CharZero K] [CommRing A] [Algebra K A] (σ : S K →ₐ[K] A) (c : K) :
    σ (P_c c) = (orderedRoots (algebraMap K A) (σ 𝕋) c).prod := by
  rw [P_c,map_list_prod,map_actual_roots]

theorem map_b1_actual [CommRing A] [Algebra K A] (σ : S K →ₐ[K] A) (c : K) :
    σ (b1 C 𝕋 c) = b1 (algebraMap K A) (σ 𝕋) c := by
  change σ.toRingHom (rootCore C 𝕋 c 1 (-1) 2 3 4) = _
  rw [map_rootCore,ringHom_alg]; rfl


theorem square_vanishes [CommRing A] [Algebra K A] (σ : S K →ₐ[K] A)
    {p : S K} (hp : σ p=0) (q : S K) (j : V) :
    σ (p^2*q)=0 ∧ σ (deriv j (p^2*q))=0 := by
  constructor
  · simp [map_mul,map_pow,hp]
  · rw [pow_two,deriv_mul,deriv_mul]
    simp [map_add,map_mul,hp]

theorem section_x_zero (c : K) : singSection c 𝕏=0 := by rw [singSection_X]; rfl

theorem section_y_minus_b1_zero (c : K) :
    singSection c (𝕐-(b1 C 𝕋 c)^2) = 0 := by
  rw [map_sub,map_pow,map_b1_actual,singSection_X,singSection_X]
  exact sub_self _

theorem section_yz_plus_p_zero [CharZero K] (c : K) :
    singSection c (𝕐*ℤz+P_c c) = 0 := by
  rw [map_add,map_mul,map_P_actual,singSection_X,singSection_X,singSection_X]
  change (b1 C₁ T₁ c)^2 * (b3 C₁ T₁ c*b4 C₁ T₁ c*b5 C₁ T₁ c) +
    (orderedRoots C₁ T₁ c).prod = 0
  simp only [orderedRoots,List.prod_cons,List.prod_nil,mul_one,b2_neg]
  ring

theorem section_y_ne [CharZero K] (c : K) : singSection c 𝕐 ≠ 0 := by
  intro h
  have h' := section_order_Y c
  rw [h,PowerSeries.order_zero] at h'
  simp at h'

theorem section_F_vanishes [CharZero K] (c : K) (j : V) :
    singSection c (F_c c 𝕐) = 0 ∧ singSection c (deriv j (F_c c 𝕐)) = 0 := by
  rw [F_double_root]
  exact square_vanishes _ (section_y_minus_b1_zero c) _ j

theorem section_Squares_vanish [CharZero K] (c : K) (j : V) :
    singSection c (𝕐*𝕏^2 + (𝕐*ℤz+P_c c)^2 + F_c c 𝕐) = 0 ∧
    singSection c (deriv j (𝕐*𝕏^2 + (𝕐*ℤz+P_c c)^2 + F_c c 𝕐)) = 0 := by
  have hX := square_vanishes (singSection c) (section_x_zero c) 𝕐 j
  rw [mul_comm (𝕏^2)] at hX
  have hZ := square_vanishes (singSection c) (section_yz_plus_p_zero c) 1 j
  simp only [mul_one] at hZ
  have hF := section_F_vanishes c j
  constructor
  · rw [map_add,map_add,hX.1,hZ.1,hF.1,add_zero,add_zero]
  · simp only [deriv_add,map_add,hX.2,hZ.2,hF.2,add_zero]

/-- The actual section lands on H_c=0, with no assumptions on geometry. -/
theorem section_H_zero [CharZero K] (c : K) : singSection c (H_c c) = 0 := by
  have h := congrArg (singSection c) (completed_square c)
  rw [(section_Squares_vanish c t).1,map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (section_y_ne c)

/-- All four ambient derivatives (including t) vanish exactly along the
actual section, not merely in a generic localization or after truncation. -/
theorem section_dH_zero [CharZero K] (c : K) (j : V) :
    singSection c (deriv j (H_c c)) = 0 := by
  have h := congrArg (fun p : S K => singSection c (deriv j p)) (completed_square c)
  change singSection c (deriv j (𝕐*H_c c)) =
    singSection c (deriv j (𝕐*𝕏^2 + (𝕐*ℤz+P_c c)^2 + F_c c 𝕐)) at h
  rw [(section_Squares_vanish c j).2,deriv_mul,map_add,map_mul,map_mul,
    section_H_zero,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (section_y_ne c)


/-- Finite polynomials inside the genuine complete series algebra. -/
def polys (K : Type*) [Field K] : Subalgebra K (S K) :=
  Algebra.adjoin K (Set.range fun u : V => (X u : S K))

theorem coord_mem (u : V) : X u ∈ polys K := Algebra.subset_adjoin (by exact ⟨u,rfl⟩)
theorem scalar_mem (a : K) : C a ∈ polys K := (polys K).algebraMap_mem a

theorem row_mem (r : Row) : rowS r ∈ polys K := by
  induction r with
  | nil => exact (polys K).zero_mem
  | cons a r ih =>
    exact (polys K).add_mem (scalar_mem (a:K)) ((polys K).mul_mem (coord_mem t) ih)

theorem rs_mem (d : ℕ) (r : Row) : rs d r ∈ polys K :=
  (polys K).mul_mem (scalar_mem _) (row_mem r)

theorem approx_mem (c : K) (p : Dual) : approxAt c 1 p ∈ polys K :=
  (polys K).add_mem (rs_mem 1 p.1) ((polys K).mul_mem (scalar_mem _) (rs_mem 1 p.2))

theorem roots_mem (c : K) (p : S K) (hp : p ∈ roots c) : p ∈ polys K := by
  rw [roots,List.mem_map] at hp
  obtain ⟨r,_,rfl⟩ := hp
  exact approx_mem c r

theorem listprod_mem (l : List (S K)) (h : ∀ a ∈ l, a ∈ polys K) :
    l.prod ∈ polys K := by
  induction l with
  | nil => exact (polys K).one_mem
  | cons a l ih =>
    exact (polys K).mul_mem (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem zip_add_mem (l m : List (S K)) (hl : ∀ a ∈ l, a ∈ polys K)
    (hm : ∀ a ∈ m, a ∈ polys K) : ∀ a ∈ List.zipWith (·+·) l m, a ∈ polys K := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | nil => simp
    | cons c m =>
      intro a ha
      simp only [List.zipWith_cons_cons,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact (polys K).add_mem (hl b (by simp)) (hm c (by simp))
      · exact ih m (fun p hp => hl p (by simp [hp]))
          (fun p hp => hm p (by simp [hp])) a ha

theorem elemS_mem (l : List (S K)) (h : ∀ a ∈ l, a ∈ polys K) :
    ∀ a ∈ elemS l, a ∈ polys K := by
  induction l with
  | nil => simp [elemS]
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih (fun a ha => h a (by simp [ha]))
    unfold elemS
    apply zip_add_mem
    · intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · exact hl _ ha
      · exact (polys K).zero_mem
    · intro a ha
      simp only [List.mem_cons,List.mem_map] at ha
      rcases ha with rfl|⟨a,ha,rfl⟩
      · exact (polys K).zero_mem
      · exact (polys K).mul_mem ((polys K).mul_mem hp hp) (hl _ ha)

theorem P_mem (c : K) : (P_c c : S K) ∈ polys K :=
  listprod_mem _ (roots_mem c)

theorem E_mem (c : K) (j : ℕ) : (E_c c j : S K) ∈ polys K := by
  unfold E_c readEntry
  cases h : (elemS (roots c))[j]? with
  | none => exact (polys K).zero_mem
  | some a => exact elemS_mem (roots c) (roots_mem c) a (List.mem_of_getElem? h)

theorem G_mem (c : K) : (G_c c 𝕐 : S K) ∈ polys K := by
  let P := polys K
  have hY (j : ℕ) := P.pow_mem (coord_mem y) j
  exact P.add_mem (P.sub_mem (P.add_mem (P.sub_mem (P.mul_mem (E_mem c 0) (hY 4))
     (P.mul_mem (E_mem c 1) (hY 3))) (P.mul_mem (E_mem c 2) (hY 2)))
       (P.mul_mem (E_mem c 3) (coord_mem y))) (E_mem c 4)

theorem H_c_mem (c : K) : (H_c c : S K) ∈ polys K := by
  let P := polys K
  exact P.add_mem (P.add_mem (P.add_mem (P.pow_mem (coord_mem x) 2)
    (P.mul_mem (coord_mem y) (P.pow_mem (coord_mem z) 2)))
      (P.mul_mem (P.mul_mem (scalar_mem (2:K)) (coord_mem z)) (P_mem c))) (G_mem c)

theorem relative_chain_polys [CommRing A] {π : S K →+* A} {D : S K → A}
    (hd : Relative π D) (f : S K) (hf : f ∈ polys K) : Chain π D f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨v,rfl⟩ := hf
    exact Relative.chain_X v
  | algebraMap a => exact hd.chain_C a
  | add f g _ _ hf hg => exact hd.chain_add hf hg
  | mul f g _ _ hf hg => exact hd.chain_mul hf hg

theorem relative_deriv_after (φ : S K →ₐ[K] S K) (j : V) :
    Relative φ.toRingHom (fun f => deriv j (φ f)) where
  add := by intro a b; rw [map_add,deriv_add]
  mul := by
    intro a b
    change deriv j (φ (a*b)) = deriv j (φ a)*φ b + φ a*deriv j (φ b)
    rw [map_mul,deriv_mul]
  const := by
    intro a
    have h : φ (C a) = C a := φ.commutes a
    rw [h,deriv_C]

/-- The actual chain rule for an arbitrary algebra substitution on H_c.
No weight preservation or linearity of the coordinate images is used. -/
theorem chain_H_c (φ : S K →ₐ[K] S K) (c : K) (j : V) :
    deriv j (φ (H_c c)) =
      deriv j (φ 𝕋)*φ (deriv t (H_c c)) +
      deriv j (φ 𝕐)*φ (deriv y (H_c c)) +
      deriv j (φ ℤz)*φ (deriv z (H_c c)) +
      deriv j (φ 𝕏)*φ (deriv x (H_c c)) :=
  relative_chain_polys (relative_deriv_after φ j) _ (H_c_mem c)


end Singular
end HigherReconstruction.D5Contact.Formal

