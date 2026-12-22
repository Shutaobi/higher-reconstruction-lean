import HigherReconstruction.XZKoszul

/-!
# The reduced xz factorization, in every total degree

Use L = (rank-one xz factorization) ⊗ K(y,0). In even degree use
(1,xy); in odd degree (x,y), where these are exterior *axis names*.
Powers of u required to reach total degree are implicit in these
bases. Thus u identifies j with j+2, not j with j+1.

Any homogeneous endomorphism is specified by two full 2×2 matrices.
Coordinates in a matrix are in row order. In End(L) the differential
is the actual signed commutator. The change of coordinates below
identifies it with Koszul(x,z,y) ⊕ Koszul(x,z,y)·ι_y. The normal
ordering on the first copy is ε_x, ι_x, ε_y (then ι_y on the right).
No statement about dimensions alone is used.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.XZ
universe u
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

abbrev Pair (R : Type u) := R × R
abbrev Blocks (R : Type u) := Four R × Four R

def act (A : Four R) (v : Pair R) : Pair R :=
  (A.1*v.1 + A.2.1*v.2, A.2.2.1*v.1 + A.2.2.2*v.2)

def mulM (A B : Four R) : Four R :=
  (A.1*B.1 + A.2.1*B.2.2.1, A.1*B.2.1 + A.2.1*B.2.2.2,
   A.2.2.1*B.1 + A.2.2.2*B.2.2.1,A.2.2.1*B.2.1 + A.2.2.2*B.2.2.2)

def scalarM (c : R) : Four R := (c,0,0,c)

theorem act_mul (A B : Four R) (v : Pair R) : act (mulM A B) v = act A (act B v) := by
  simp [act,mulM]; constructor <;> ring

def actLinear (A : Four R) : Pair R →ₗ[R] Pair R where
  toFun := act A
  map_add' x y := by simp [act]; constructor <;> ring
  map_smul' c x := by simp [act]; constructor <;> ring

theorem all_linear_maps (f : Pair R →ₗ[R] Pair R) : ∃! A, actLinear A = f := by
  refine ⟨((f (1,0)).1,(f (0,1)).1,(f (1,0)).2,(f (0,1)).2),?_,?_⟩
  · apply LinearMap.ext; rintro ⟨a,b⟩
    have hv : (a,b) = a • ((1,0) : Pair R) + b • ((0,1) : Pair R) := by simp
    rw [show f (a,b) = _ from congrArg f hv,map_add,map_smul,map_smul]
    simp [actLinear,act,mul_comm,Prod.ext_iff]
  · intro A h
    subst f
    simp [actLinear,act]

def leftD (x z y : R) : Four R := (z,-y,0,x)
def rightD (x z y : R) : Four R := (x,y,0,z)

def cornerD (x z y : R) (j : ℤ) : Four R :=
  if j%2=0 then leftD x z y else rightD x z y

theorem next (j : ℤ) : (j+1)%2=0 ↔ ¬ j%2=0 := by omega

theorem curvature (x z y : R) (j : ℤ) :
    mulM (cornerD x z y (j+1)) (cornerD x z y j) = scalarM (x*z) := by
  by_cases h : j%2=0 <;> simp [cornerD,next,h,mulM,leftD,rightD,scalarM,mul_comm]

/-- Composition: degree r of the inner factor determines which outer block acts. -/
def prod (r : ℤ) (F G : Blocks R) : Blocks R :=
  if r%2=0 then (mulM F.1 G.1,mulM F.2 G.2)
  else (mulM F.2 G.1,mulM F.1 G.2)

def internalD (x z y : R) (j : ℤ) (F : Blocks R) : Blocks R :=
  let D := (leftD x z y, rightD x z y)
  if j%2=0 then prod j D F - prod 1 F D else prod j D F + prod 1 F D

def evenForm (c : Blocks R) : Blocks R :=
  let (s,a,b,d) := c.1
  let (p,q,r,w) := c.2
  ((s,-q,b,a+s+r+w),(a+s,p,-d,s+r))

def oddForm (c : Blocks R) : Blocks R :=
  let (p,q,r,w) := c.1
  let (s,a,b,d) := c.2
  ((p,-a-s,r,d+q),(q,s,-r-w,b+p))

def readEven (M : Blocks R) : Blocks R :=
  let (a,b,c,d) := M.1
  let (l,m,n,r) := M.2
  ((a,-a+l,c,-n),(m,-b,-a+r,a+d-l-r))

def readOdd (M : Blocks R) : Blocks R :=
  let (a,b,c,d) := M.1
  let (l,m,n,r) := M.2
  ((a,l,c,-c-n),(m,-b-m,-a+r,d-l))

def form (j : ℤ) : Blocks R → Blocks R := if j%2=0 then evenForm else oddForm
def readForm (j : ℤ) : Blocks R → Blocks R := if j%2=0 then readEven else readOdd

@[simp] theorem form_read (j : ℤ) (M : Blocks R) : form j (readForm j M) = M := by
  by_cases h : j%2=0 <;>
    simp [form, readForm,h,evenForm,oddForm,readEven,readOdd,Prod.ext_iff]
  all_goals repeat' first | constructor | ring

@[simp] theorem read_form (j : ℤ) (c : Blocks R) : readForm j (form j c) = c := by
  by_cases h : j%2=0 <;>
    simp [form, readForm,h,evenForm,oddForm,readEven,readOdd,Prod.ext_iff]
  all_goals repeat' first | constructor | ring

@[simp] theorem form_zero (j : ℤ) : form j (0 : Blocks R) = 0 := by
  by_cases h : j%2=0 <;> simp [form,h,evenForm,oddForm,Prod.ext_iff]

theorem form_injective (j : ℤ) : Function.Injective (form (R := R) j) :=
  Function.LeftInverse.injective (read_form j)

theorem form_add (j : ℤ) (v w : Blocks R) : form j (v+w) = form j v + form j w := by
  by_cases h : j%2=0 <;>
    simp [form,h,evenForm,oddForm] <;>
    repeat' first | constructor | ring

def splitD (x z y : R) (j : ℤ) (c : Blocks R) : Blocks R :=
  if j%2=0 then (ke x z y c.1,ko x z y c.2) else (ko x z y c.1,ke x z y c.2)

theorem form_D (x z y : R) (j : ℤ) (c : Blocks R) :
    internalD x z y j (form j c) = form (j+1) (splitD x z y j c) := by
  by_cases h : j%2=0 <;>
    simp [internalD,prod,mulM,leftD,rightD,form,next,h,evenForm,oddForm,splitD,ke,ko] <;>
    repeat' first | constructor | ring

@[simp] theorem splitD_sq (x z y : R) (j : ℤ) (c : Blocks R) :
    splitD x z y (j+1) (splitD x z y j c) = 0 := by
  by_cases h : j%2=0 <;> simp [splitD,next,h,ke_ko,ko_ke]

@[simp] theorem internalD_sq (x z y : R) (j : ℤ) (M : Blocks R) :
    internalD x z y (j+1) (internalD x z y j M) = 0 := by
  rw [← form_read j M, form_D, form_D, splitD_sq, form_zero]

#print axioms all_linear_maps
#print axioms curvature
#print axioms form_D
#print axioms internalD_sq
end HigherReconstruction.AbsoluteFixture.XZ
