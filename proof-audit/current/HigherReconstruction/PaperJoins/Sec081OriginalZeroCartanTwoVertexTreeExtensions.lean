import HigherReconstruction.PaperJoins.Sec081D5OriginalClosedVertexCharacters
import HigherReconstruction.PaperJoins.Sec081OriginalStrictRawFromKarArrowsAndBCLNegative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! For each ACTUAL edge of the affine D5 tree at the zero Cartan point, an
honest upper-triangular two-dimensional representation joins its two
one-dimensional vertex characters. A central element has equal value at
the two ends: the nonzero original arrow forces equal diagonal entries.
This makes the six characters restrict to ONE scalar on the centre without
assuming any faithful McKay representation or a completed algebra universal. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer Moment.Transfer.Extending
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

private abbrev TwoMatrix81 (K : Type u) := Matrix (Fin 2) (Fin 2) K

def oldUpperTri81 (K : Type u) [Field K] : Subalgebra K (TwoMatrix81 K) where
  carrier := {M | M 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by change (1:TwoMatrix81 K) 1 0=0; simp
  add_mem' := by intro M N hM hN; change M 1 0 + N 1 0 = 0; rw [hM,hN,zero_add]
  mul_mem' := by
    intro M N hM hN
    change (M*N) 1 0=0
    have a : M 1 0=0 := hM
    have b : N 1 0=0 := hN
    simp [Matrix.mul_apply,Fin.sum_univ_two,a,b]
  algebraMap_mem' k := by
    change (algebraMap K (TwoMatrix81 K) k) 1 0=0
    simp [Algebra.algebraMap_eq_smul_one]

variable {K : Type u} [Field K]
def oldCell81 (a b c : K) : oldUpperTri81 K := ⟨!![a,b;0,c],rfl⟩
private theorem oldCellOne81 : oldCell81 (1:K) 0 1=1 := by
  apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;> rfl
private theorem oldCellZero81 : oldCell81 (0:K) 0 0=0 := by
  apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;> rfl
private theorem oldCellMul81 (a b c x y z : K) :
    oldCell81 a b c * oldCell81 x y z = oldCell81 (a*x) (a*y+b*z) (c*z) := by
  apply Subtype.ext; ext p q
  change ((!![a,b;0,c]:TwoMatrix81 K)* !![x,y;0,z]) p q = _
  fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply,Fin.sum_univ_two,oldCell81]
private theorem oldCellAdd81 (a b c x y z : K) :
    oldCell81 a b c + oldCell81 x y z = oldCell81 (a+x) (b+y) (c+z) := by
  apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;> simp [oldCell81]
def oldDiagonal81 (p : Fin 2) : oldUpperTri81 K →ₐ[K] K where
  toFun M := M.val p p
  map_zero' := rfl
  map_one' := by change (1:TwoMatrix81 K) p p=1; simp
  map_add' _ _ := rfl
  map_mul' M N := by
    change (M.val*N.val) p p=M.val p p*N.val p p
    have a : M.val 1 0=0 := M.property
    have b : N.val 1 0=0 := N.property
    fin_cases p <;> simp [Matrix.mul_apply,Fin.sum_univ_two,a,b]
  commutes' k := by
    change (algebraMap K (TwoMatrix81 K) k) p p = k
    simp [Algebra.algebraMap_eq_smul_one]
theorem oldDiagFirst81 (a b c : K) : oldDiagonal81 0 (oldCell81 a b c)=a := rfl
theorem oldDiagLast81 (a b c : K) : oldDiagonal81 1 (oldCell81 a b c)=c := rfl
theorem oldArrowForcesEqual81 (M : oldUpperTri81 K)
    (com : M * oldCell81 0 1 0 = oldCell81 0 1 0 * M) :
    oldDiagonal81 0 M = oldDiagonal81 1 M := by
  have he := congrArg (fun q : oldUpperTri81 K => q.val 0 1) com
  change (M.val*(!![0,1;0,0]:TwoMatrix81 K)) 0 1=
      ((!![0,1;0,0]:TwoMatrix81 K)*M.val) 0 1 at he
  simpa [oldDiagonal81,Matrix.mul_apply,Fin.sum_univ_two] using he

abbrev OldKarLink81 := Sum Bool Edge
def oldFrom81 : OldKarLink81 → Option Moment.V
 | .inl false => none | .inl true => some 1 | .inr a => some (src a)
def oldTo81 : OldKarLink81 → Option Moment.V
 | .inl false => some 1 | .inl true => none | .inr a => some (src (rev a))
def oldHit81 (v w : Option Moment.V) : K := if v=w then 1 else 0
def oldProjection81 (l : OldKarLink81) (v : Option Moment.V) : oldUpperTri81 K :=
  oldCell81 (oldHit81 v (oldFrom81 l)) 0 (oldHit81 v (oldTo81 l))
def oldTestArrow81 (l a : OldKarLink81) : oldUpperTri81 K :=
  if a=l then oldCell81 0 1 0 else 0

private theorem oldMarkSum81 (k : Option Moment.V) :
    oldHit81 none k + (oldHit81 (some 0) k + oldHit81 (some 1) k + oldHit81 (some 2) k +
      oldHit81 (some 3) k + oldHit81 (some 4) k) = (1:K) := by
  rcases k with _|k
  · simp [oldHit81]
  · fin_cases k
    · change (0:K)+(1+0+0+0+0)=1; simp
    · change (0:K)+(0+1+0+0+0)=1; simp
    · change (0:K)+(0+0+1+0+0)=1; simp
    · change (0:K)+(0+0+0+1+0)=1; simp
    · change (0:K)+(0+0+0+0+1)=1; simp

private theorem oldProjectionOrth81 (l : OldKarLink81) (v w : Option Moment.V) :
    (oldProjection81 (K:=K) l v) * oldProjection81 l w =
      if v=w then oldProjection81 l v else 0 := by
  by_cases h : v=w
  · subst w; rw [if_pos rfl]
    unfold oldProjection81 oldHit81
    rw [oldCellMul81]
    split_ifs <;> simp
  · rw [if_neg h,← oldCellZero81]
    unfold oldProjection81 oldHit81
    rw [oldCellMul81]
    split_ifs <;> simp_all
private theorem oldLeftArrow81 (l a : OldKarLink81) :
    oldProjection81 (K:=K) l (oldFrom81 a) * oldTestArrow81 l a = oldTestArrow81 l a := by
  by_cases eq : a=l
  · subst a; simp [oldTestArrow81,oldProjection81,oldHit81,oldCellMul81]
  · simp [oldTestArrow81,eq]
private theorem oldRightArrow81 (l a : OldKarLink81) :
    oldTestArrow81 (K:=K) l a * oldProjection81 l (oldTo81 a) = oldTestArrow81 l a := by
  by_cases eq : a=l
  · subst a; simp [oldTestArrow81,oldProjection81,oldHit81,oldCellMul81]
  · simp [oldTestArrow81,eq]
private theorem oldArrowSquareZero81 (l a b : OldKarLink81) :
    oldTestArrow81 (K:=K) l a * oldTestArrow81 l b=0 := by
  by_cases h : a=l <;> by_cases h' : b=l <;> simp [oldTestArrow81,h,h',oldCellMul81,oldCellZero81]

variable {R : Type u} [CommRing R] [Algebra R K]
local instance oldTriBase81 : Algebra R (oldUpperTri81 K) := Algebra.compHom _ (algebraMap R K)
private theorem oldUnderlyingSZero81 {r : R} (hr : algebraMap R K r=0) (y : oldUpperTri81 K) :
    r • y=0 := by
  rw [Algebra.smul_def]
  change algebraMap K (oldUpperTri81 K) (algebraMap R K r)*y=0
  rw [hr,map_zero,zero_mul]

def actualTwoVertexExtension81 (b : Weyl.Vec R) (origin : ∀ j, algebraMap R K (b j)=0)
    (l : OldKarLink81) : Extending.Extended b (oldUpperTri81 K) where
  E := oldProjection81 l
  X a := oldTestArrow81 l (.inr a)
  U := oldTestArrow81 l (.inl false)
  Z := oldTestArrow81 l (.inl true)
  ortho := oldProjectionOrth81 l
  source a := oldLeftArrow81 l (.inr a)
  target a := oldRightArrow81 l (.inr a)
  sourceU := oldLeftArrow81 l (.inl false)
  targetU := oldRightArrow81 l (.inl false)
  sourceZ := oldLeftArrow81 l (.inl true)
  targetZ := oldRightArrow81 l (.inl true)
  extra := by rw [oldArrowSquareZero81,oldUnderlyingSZero81 (by simp [origin])]
  first := by rw [oldArrowSquareZero81,oldUnderlyingSZero81 (by simp [origin])]
  second := by rw [oldArrowSquareZero81,oldArrowSquareZero81,oldArrowSquareZero81,
    oldUnderlyingSZero81 (by simp [origin]),sub_zero,sub_zero]
  fork := by rw [oldArrowSquareZero81,oldArrowSquareZero81,oldArrowSquareZero81,
    oldUnderlyingSZero81 (by simp [origin]),add_zero,sub_zero]
  pos := by rw [oldArrowSquareZero81,oldUnderlyingSZero81 (by simp [origin])]
  neg := by rw [oldArrowSquareZero81,oldUnderlyingSZero81 (by simp [origin])]
  one := by simp only [oldProjection81,oldCellAdd81,zero_add,oldMarkSum81,oldCellOne81]

#print axioms actualTwoVertexExtension81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
end
