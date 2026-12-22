import HigherReconstruction.D5GeoMcKayDualMark
import HigherReconstruction.D5GeoPaths

/-!
# Generator-level check for Dic₃ (binary dihedral D₅)

Use r^6=1, s²=r³, srs⁻¹=r⁻¹. The four one-dimensional characters
have (r,s)=(z²,z) for z∈{1,−1,ι,−ι}. The two standard two-dimensional
matrices use (r·x,s·x)=((q*x₁,q'*x₂),(e*x₂,x₁)),
with (q,q',e)=(a,b,−1) or (a²,b²,1). The marked arm attachment is
verified by explicit intertwiners for BOTH generators, not by ranks.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.McKayWeights
universe u
variable {k : Type u} [Field k]

def rot (a b : k) (x : k × k) : k × k := (a*x.1,b*x.2)
def refl (e : k) (x : k × k) : k × k := (e*x.2,x.1)
def pair (e : k) (x y : k × k) : k := x.1*y.2 + e*x.2*y.1

theorem pair_rot (a b e : k) (h : a*b=1) (x y : k × k) :
    pair e (rot a b x) (rot a b y) = pair e x y := by
  calc
    _ = (a*b) * pair e x y := by unfold pair rot; dsimp; ring
    _ = _ := by rw [h,one_mul]

theorem pair_refl (e : k) (h : e*e=1) (x y : k × k) :
    pair e (refl e x) (refl e y) = pair e x y := by
  unfold pair refl
  dsimp
  linear_combination (x.1*y.2) * h

theorem pair_nondegenerate (e : k) (he : e ≠ 0) {x : k × k}
    (h : ∀ y, pair e x y = 0) : x = 0 := by
  have h₁ := h (0,1)
  have h₂ := h (1,0)
  simp only [pair, mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_left he)

theorem pair_weight_two (a b : k) (h : a*b=1) (x y : k × k) :
    pair 1 (rot (a^2) (b^2) x) (rot (a^2) (b^2) y) = pair 1 x y := by
  apply pair_rot
  rw [←mul_pow,h,one_pow]

inductive Leaf | free | long | plus | minus
  deriving DecidableEq

def Leaf.s (ι : k) : Leaf → k
  | .free => 1
  | .long => -1
  | .plus => ι
  | .minus => -ι

def Leaf.r (ι : k) (v : Leaf) : k := (v.s ι)^2

def Leaf.dual : Leaf → Leaf
  | .free => .free
  | .long => .long
  | .plus => .minus
  | .minus => .plus

theorem leaf_dual_weights (ι : k) (hι : ι^2 = -1) (v : Leaf) :
    v.s ι * v.dual.s ι = 1 ∧ v.r ι * v.dual.r ι = 1 := by
  have hs : v.s ι * v.dual.s ι = 1 := by
    cases v with
    | free => simp [Leaf.s,Leaf.dual]
    | long => simp [Leaf.s,Leaf.dual]
    | plus =>
      change ι * -ι = 1
      rw [mul_neg,←sq,hι,neg_neg]
    | minus =>
      change -ι * ι = 1
      rw [neg_mul,←sq,hι,neg_neg]
  exact ⟨hs,by rw [Leaf.r,Leaf.r,←mul_pow,hs,one_pow]⟩

def longFrame (x : k × k) : k × k := (x.1,-x.2)
def spinFrame (z : k) (x : k × k) : k × k := (x.2,z*x.1)

theorem long_twist (a b : k) (x : k × k) :
    longFrame (rot a b x) = rot a b (longFrame x) ∧
    longFrame ((-1:k) • refl (-1) x) = refl (-1) (longFrame x) := by
  constructor <;> apply Prod.ext <;> simp [longFrame,rot,refl]

theorem spinFrame_bijective (z : k) (hz : z ≠ 0) :
    Function.Bijective (spinFrame z) := by
  refine ⟨?_,?_⟩
  · intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ hz h₂) h₁
  · intro x
    refine ⟨(z⁻¹*x.2,x.1),Prod.ext rfl ?_⟩
    change z*(z⁻¹*x.2)=x.2
    rw [←mul_assoc,mul_inv_cancel₀ hz,one_mul]

theorem spin_twist (a b z : k) (ab : a*b=1) (ha : a^3 = -1)
    (hz : z^2 = -1) (x : k × k) :
    spinFrame z ((-1:k) • rot a b x) = rot (a^2) (b^2) (spinFrame z x) ∧
    spinFrame z (z • refl (-1) x) = refl 1 (spinFrame z x) := by
  have aa : a^2 = -b := by
    calc
      a^2 = a^2*(a*b) := by rw [ab,mul_one]
      _ = a^3*b := by ring
      _ = -b := by rw [ha,neg_one_mul]
  have hb : b^3 = -1 := by
    have hp : a^3 * b^3 = 1 := by rw [←mul_pow,ab,one_pow]
    rw [ha,neg_one_mul] at hp
    linear_combination -hp
  have bb : b^2 = -a := by
    calc
      b^2 = b^2 * (a*b) := by rw [ab,mul_one]
      _ = a*b^3 := by ring
      _ = -a := by rw [hb,mul_neg_one]
  constructor
  · apply Prod.ext
    all_goals simp [spinFrame,rot,aa,bb]
    ring
  · apply Prod.ext
    · simp [spinFrame,refl]
    · change z*(z*((-1:k)*x.2)) = x.2
      linear_combination (-x.2) * hz

inductive Label | leaf (v : Leaf) | nat | second
  deriving DecidableEq

def Label.mark : Label → Option Geometry.Moment.V
  | .leaf .free => none
  | .leaf .long => some 0
  | .nat => some 1
  | .second => some 2
  | .leaf .plus => some 3
  | .leaf .minus => some 4

def Label.dual : Label → Label
  | .leaf v => .leaf v.dual
  | .nat => .nat
  | .second => .second

theorem marked_dual (l : Label) :
    l.dual.mark = l.mark.map (Equiv.swap (3 : Geometry.Moment.V) 4) := by
  cases l with
  | leaf v => cases v <;> decide
  | nat => decide
  | second => decide

theorem longFrame_involution (x : k × k) : longFrame (longFrame x) = x := by
  cases x
  simp [longFrame]

theorem generator_traces (a b : k) (ab : a*b=1) (ha : a^2-a+1=0) :
    a+b=1 ∧ a^2+b^2 = -1 := by
  have e : a+b=1 := by linear_combination b*ha - (a-1)*ab
  refine ⟨e,?_⟩
  have q := congrArg (fun x : k => x^2) e
  linear_combination q - 2*ab

#print axioms longFrame_involution
#print axioms generator_traces

#print axioms marked_dual

#print axioms pair_rot
#print axioms pair_refl
#print axioms pair_nondegenerate
#print axioms pair_weight_two
#print axioms leaf_dual_weights
#print axioms long_twist
#print axioms spinFrame_bijective
#print axioms spin_twist
end HigherReconstruction.D5Contact.Formal.Geometry.McKayWeights
