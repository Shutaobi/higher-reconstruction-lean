import HigherReconstruction.AbsoluteToeplitz
import HigherReconstruction.AbsoluteOddH0

/-!
# A multiplicative family of lifts on the graded absolute resolution

The η term sends η p_n to e times the lowered column, hence
aη p_n to −ea times that column. It kills eη p_n and eaη p_n.
This sign is required for bimodule-linearity. Composition, not a
postulated multiplication on a pair, computes the multiplicative law.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp
universe u
variable {k : Type u} [Field k]

abbrev Maps (k : Type u) [Field k] := ℤ → P k →ₗ[k] P k

structure ChainMap (F : Maps k) : Prop where
  uAct (j : ℤ) : F (j+2) = F j
  sAct (j : ℤ) (x : P k) : F j (shiftS x) = shiftS (F j x)
  eAct (j : ℤ) (x : P k) : F (j+1) (shiftE j x) = shiftE j (F j x)
  aAct (j : ℤ) (x : P k) : F (j+1) (shiftA j x) = shiftA j (F j x)
  dAct (j : ℤ) (x : P k) : F (j+1) (d j x) = d j (F j x)

def evenLift (a b : PowerSeries k) : P k →ₗ[k] P k where
  toFun x := (T a x.1, T a x.2.1 - T b x.2.2.2, T a x.2.2.1, T a x.2.2.2)
  map_add' x y := by simp [sub_add_sub_comm]
  map_smul' c x := by simp [smul_sub]

def oddLift (a b : PowerSeries k) : P k →ₗ[k] P k where
  toFun x := (T a x.1 + T b x.2.2.1, T a x.2.1, T a x.2.2.1, T a x.2.2.2)
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

def L (a b : PowerSeries k) : Maps k :=
  fun j => if j%2 = 0 then evenLift a b else oddLift a b

theorem evenLift_apply (a b : PowerSeries k) (x : P k) :
    evenLift a b x = (T a x.1, T a x.2.1 - T b x.2.2.2, T a x.2.2.1, T a x.2.2.2) := rfl

theorem oddLift_apply (a b : PowerSeries k) (x : P k) :
    oddLift a b x = (T a x.1 + T b x.2.2.1, T a x.2.1, T a x.2.2.1, T a x.2.2.2) := rfl

theorem L_chain (a b : PowerSeries k) : ChainMap (L a b) := by
  constructor
  · intro j; simp [L]
  · intro j x
    by_cases h : j % 2 = 0 <;> simp [h,L,evenLift_apply,oddLift_apply,shiftS_apply,T_S]
  · intro j x
    by_cases h : j % 2 = 0 <;>
      simp [h,parity_next,L,evenLift_apply,oddLift_apply,shiftE_apply]
  · intro j x
    by_cases h : j % 2 = 0 <;>
      simp [h,parity_next,L,evenLift_apply,oddLift_apply,shiftA,shiftA₀_apply,sub_eq_add_neg]
    abel
  · intro j x
    by_cases h : j % 2 = 0 <;>
      simp [h,parity_next,L,evenLift_apply,oddLift_apply,d,d₀_apply,T_B,T_lower]
    abel

theorem L_aug (a b : PowerSeries k) (j : ℤ) (x : P k) :
    aug (L a b j x) = (writePS a b).val j x := by
  by_cases h : j%2=0 <;> simp [h,L,evenLift_apply,oddLift_apply,aug_apply,writePS_apply,T_eval]

theorem L_id (j : ℤ) (x : P k) : L (1 : PowerSeries k) 0 j x = x := by
  by_cases h : j%2=0 <;> simp [h,L,evenLift_apply,oddLift_apply]

theorem L_zero (j : ℤ) (x : P k) : L (0 : PowerSeries k) 0 j x = 0 := by
  by_cases h : j%2=0 <;> simp [h,L,evenLift_apply,oddLift_apply]

theorem L_comp (a b c f : PowerSeries k) (j : ℤ) (x : P k) :
    L a b j (L c f j x) = L (a*c) (a*f+b*c) j x := by
  by_cases h : j%2=0 <;>
    simp [h,L,evenLift_apply,oddLift_apply,T_mul,T_add] <;> abel

/-- The second summand is square-zero already on these lifts. -/
theorem L_nil (b f : PowerSeries k) (j : ℤ) (x : P k) :
    L 0 b j (L 0 f j x) = 0 := by rw [L_comp]; simp [L_zero]

def precompose (g : cochains k 0) {F : Maps k} (hf : ChainMap F) : cochains k 0 :=
  ⟨fun j => (g.val j).comp (F j), by
    constructor
    · intro j; rw [(equivariant g).uAct, hf.uAct]
    · intro j x; simp only [LinearMap.comp_apply,hf.sAct,(equivariant g).sAct]
    · intro j x; simp only [LinearMap.comp_apply,hf.eAct,(equivariant g).eAct]
    · intro j x; simp only [LinearMap.comp_apply,hf.aAct,(equivariant g).aAct]⟩

theorem precompose_apply (g : cochains k 0) {F : Maps k} (hf : ChainMap F) (j : ℤ) (x : P k) :
    (precompose g hf).val j x = g.val j (F j x) := rfl

theorem precompose_L (a b c f : PowerSeries k) :
    precompose (writePS a b) (L_chain c f) = writePS (a*c) (a*f+b*c) := by
  apply Subtype.ext; funext j; apply LinearMap.ext; intro x
  rw [precompose_apply,← L_aug,L_comp,L_aug]

def cochainProduct (g f : cochains k 0) : cochains k 0 :=
  precompose g (L_chain (readPS f).1 (readPS f).2)

theorem cochain_coordinates (g f : cochains k 0) :
    readPS (cochainProduct g f) =
      ((readPS g).1 * (readPS f).1,
       (readPS g).1 * (readPS f).2 + (readPS g).2 * (readPS f).1) := by
  unfold cochainProduct
  rw [← write_read g,precompose_L,read_write,read_write]

/-- The product is defined by composing the first representative with a
lift of the second to its resolution, then returning to the quotient. -/
def yoneda (g f : AbsoluteH0 k) : AbsoluteH0 k :=
  (absRepresentatives k).symm (cochainProduct (absRepresentatives k g) (absRepresentatives k f))

theorem yoneda_rep (g f : AbsoluteH0 k) :
    absRepresentatives k (yoneda g f) = cochainProduct
      (absRepresentatives k g) (absRepresentatives k f) := LinearEquiv.apply_symm_apply _ _

theorem abs_read (g : AbsoluteH0 k) :
    absoluteH0Equiv k g = readPS (absRepresentatives k g) := rfl

set_option maxHeartbeats 500000 in
theorem yoneda_coordinates (g f : AbsoluteH0 k) :
    absoluteH0Equiv k (yoneda g f) =
      ((absoluteH0Equiv k g).1 * (absoluteH0Equiv k f).1,
       (absoluteH0Equiv k g).1 * (absoluteH0Equiv k f).2 +
         (absoluteH0Equiv k g).2 * (absoluteH0Equiv k f).1) := by
  simp only [abs_read,yoneda_rep,cochain_coordinates]

set_option maxHeartbeats 900000 in
theorem extra_sq_zero (b f : PowerSeries k) :
    yoneda ((absoluteH0Equiv k).symm (0,b)) ((absoluteH0Equiv k).symm (0,f)) = 0 := by
  apply (absoluteH0Equiv k).injective
  rw [yoneda_coordinates]
  simp

#print axioms L_chain
#print axioms L_aug
#print axioms L_comp
#print axioms cochain_coordinates
#print axioms yoneda_coordinates
#print axioms extra_sq_zero
end HigherReconstruction.AbsoluteFixture
