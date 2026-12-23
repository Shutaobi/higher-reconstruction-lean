import HigherReconstruction.DiagonalWalkDegree
import HigherReconstruction.DiagonalGraphSeam
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
open DiagonalTower DiagonalEnriched DiagonalWeights
open HigherReconstruction.PointRecovery.Morita.Table

universe u v w w'
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d j : S} {p q r n : ℤ}

/-- The multiplication order is target first; a shape records actual objects
and all input degrees but no arrows in the slots. -/
inductive Layout (S : Type w) (x : S) : S → Type w where
  | nil : Layout S x x
  | cons {y : S} (z : S) (p : ℤ) (tail : Layout S x y) : Layout S x z

def layout (v : Walk L x y) : Layout S x y :=
  Walk.rec (motive:=fun y _ => Layout S x y) Layout.nil
    (fun {_ z p} _ _ t => Layout.cons z p t) v

def Layout.grades : {y : S} → Layout S x y → List ℤ
  | _, .nil => []
  | _, .cons _ p t => p :: t.grades

def degrees (w : Walk L x y) : List ℤ := (layout w).grades

@[simp] theorem degrees_nil : degrees (Walk.nil (L:=L) x) = [] := rfl
@[simp] theorem degrees_cons (a : (L.hom y z).X p) (w : Walk L x y) :
    degrees (.cons a w) = p :: degrees w := rfl
@[simp] theorem degrees_append (v : Walk L y z) (w : Walk L x y) :
    degrees (v.append w) = degrees v ++ degrees w := by
  induction v with
  | nil => rfl
  | cons a t ih => rw [Walk.append_cons,degrees_cons,degrees_cons,ih,List.cons_append]

def ar (l : List ℤ) : ℤ := l.length
@[simp] theorem ar_nil : ar [] = 0 := rfl
@[simp] theorem ar_cons (p : ℤ) (l : List ℤ) : ar (p::l) = ar l+1 := by simp [ar]
@[simp] theorem ar_append (a b : List ℤ) : ar (a++b) = ar a+ar b := by simp [ar]
theorem walk_wt (w : Walk L x y) : w.deg = (degrees w).sum - ar (degrees w) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp only [Walk.deg_cons,degrees_cons,List.sum_cons,ar_cons,ih]; omega

/-- Iterated curried linear maps, i.e. Hom out of the ordered tensor
product. Empty tensor is k: evaluation at 1 identifies its Hom with V. -/
def Cur (L : Table.{u,v,w} k S) {x : S} : {y : S} → Layout S x y → ModuleCat.{v} k → ModuleCat.{v} k
  | _, .nil, V => V
  | _, @Layout.cons _ _ y z p t, V =>
      ModuleCat.of k ((L.hom y z).X p →ₗ[k] Cur L t V)

def evalAt {V V' : ModuleCat.{v} k} (a : V) : (V →ₗ[k] V') →ₗ[k] V' where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ev (V : ModuleCat.{v} k) : {y : S} → (w : Walk L x y) → Cur L (layout w) V →ₗ[k] V
  | _, .nil _ => LinearMap.id
  | _, .cons a t => (ev V t).comp (evalAt (V:=ModuleCat.of k _) a)

/-- One factor of the product for each object chain and tuple of integer
degrees. There is no support condition on the arities. -/
abbrev Product (L : Table.{u,v,w} k S) (r : ℤ) :=
  ∀ (x y : S) (l : Layout S x y) (n : ℤ),
    l.grades.sum - ar l.grades + r = n → Cur L l (ModuleCat.of k ((L.hom x y).X n))

private def component (P : Product L r) (x y : S) (n : ℤ) (l : Layout S x y) :
    Cur L l (ModuleCat.of k ((L.hom x y).X n)) :=
  if e : l.grades.sum - ar l.grades + r = n then P x y l n e else 0

def terms (P : Product L r) : Walk.TermsAt L r := fun {x y n} w _ =>
  ev (ModuleCat.of k ((L.hom x y).X n)) w (component P x y n (layout w))

theorem on_component (P : Product L r) (w : Walk L x y) (h : w.deg+r=n) :
    terms P w h = ev (ModuleCat.of k ((L.hom x y).X n)) w
      (P x y (layout w) n (by change (degrees w).sum-ar (degrees w)+r=n; rw [←walk_wt w,h])) := by
  have j : (layout w).grades.sum-ar (layout w).grades+r=n := by
    change (degrees w).sum-ar (degrees w)+r=n
    rw [←walk_wt w,h]
  simp only [terms,component,dif_pos j]

private theorem slot_read (V : ModuleCat.{v} k) (v : Walk L y z) (t : Walk L x d) (p : ℤ) :
    ∀ (f : ∀ l : Layout S x z, Cur L l V),
      ∃ e : (L.hom d y).X p →ₗ[k] V, ∀ a, ev V (v.append (.cons a t))
        (f (layout (v.append (.cons a t)))) = e a := by
  induction v with
  | nil =>
    intro f
    exact ⟨(ev V t).comp (f (.cons _ p (layout t))),fun _ => rfl⟩
  | @cons mid dest q b v ih =>
    intro f
    let g : ∀ l : Layout S x mid, Cur L l V := fun l =>
      (show (L.hom mid dest).X q →ₗ[k] Cur L l V from f (.cons dest q l)) b
    obtain ⟨e,he⟩ := ih g
    refine ⟨e,fun a => ?_⟩
    exact he a

theorem terms_linear (P : Product L r) : Walk.Multilinear (terms P) := by
  intro x y z d p n v t _
  exact slot_read (ModuleCat.of k ((L.hom x z).X n)) v t p (component P x z n)

def gamma : List ℤ → ℤ
  | [] => 0
  | a::l => ar l*a + gamma l

private theorem gamma_append (x y : List ℤ) :
    gamma (x++y) = gamma x + ar y*x.sum + gamma y := by
  induction x with
  | nil => simp [gamma]
  | cons a x ih =>
    simp only [List.cons_append,gamma,ar_append,ih,List.sum_cons]
    ring

/-- Lowen (9) followed by the degree involution on each of the same arrows. -/
def signExp (r : ℤ) (l : List ℤ) := (ar l+1)*(r-ar l)+gamma l

def translate (f : Walk.TermsAt L r) : Walk.TermsAt L r :=
  fun v h => twist (signExp r (degrees v)) (f v h)

theorem translate_linear {f : Walk.TermsAt L r} (hf : Walk.Multilinear f) :
    Walk.Multilinear (translate f) := by
  intro x y z d p n v t h
  obtain ⟨e,eh⟩ := hf v t h
  let s := signExp r (degrees v ++ p::degrees t)
  refine ⟨if s % 2 = 0 then e else -e,fun a => ?_⟩
  change twist (signExp _ (degrees (v.append (.cons a t)))) (Walk.Slot f v t h a) = _
  rw [degrees_append,degrees_cons,eh]
  change twist s (e a) = _
  unfold twist
  split <;> rfl

private theorem repeatTw {A : Type*} [AddCommGroup A] (i j : ℤ) (a : A) :
    twist i (twist j a) = twist (i+j) a := by
  unfold twist
  split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl

private theorem negTw {A : Type*} [AddCommGroup A] (i : ℤ) (a : A) :
    -twist i a = twist (i+1) a := (twist_succ _ _).symm

private theorem twAdd {A : Type*} [AddCommGroup A] (i : ℤ) (a b : A) :
    twist i (a+b) = twist i a + twist i b := by unfold twist; split <;> abel

private theorem twSub {A : Type*} [AddCommGroup A] (i : ℤ) (a b : A) :
    twist i (a-b) = twist i a - twist i b := by unfold twist; split <;> abel

private theorem twEven {A : Type*} [AddCommGroup A] {i j : ℤ} (t : ℤ) (e : i=j+2*t) (a : A) :
    twist i a = twist j a := by
  have h : i%2=j%2 := by omega
  unfold twist; rw [h]

private theorem twL (s : ℤ) (g : p+q=n) (a : (L.hom y z).X p) (b : (L.hom x y).X q) :
    L.m g (twist s a) b = twist s (L.m g a b) := by
  unfold twist; split <;> simp

/-- Independent ordinary [d,-] and [m,-] faces, in multiplication order,
as in Lowen §2.7 (ii),(iii). All coefficients below use the UNSUSPENDED
prefix sum and its length. They do not use Walk.rhs or its components. -/
private def dFront (f : Walk.TermsAt L r) (w : Walk L x y) :
    w.deg+r+1=n → (L.hom x y).X n :=
  Walk.rec (motive:=fun y w => w.deg+r+1=n → (L.hom x y).X n)
    (fun _ => 0)
    (fun {_ _ p} a t _ h =>
      let l := ar (p :: degrees t)
      twist (l+(r+1-l)*p) (L.m (by rw [Walk.deg_cons] at h; omega) a (f t rfl))) w

private def dOne (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (t : Walk L x d) (h : v.deg+(p-1+t.deg)+r+1=n) : (L.hom x z).X n :=
  twist (r+(degrees v).sum) (Walk.Slot f v t (by omega) ((L.hom d y).d p a))

private def dMerge (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom j d).X q) (t : Walk L x j) (h : v.deg+(p-1+(q-1+t.deg))+r+1=n) : (L.hom x z).X n :=
  twist (ar (degrees v++p::q::degrees t)+(ar (degrees v)+1))
    (Walk.Slot f v t (p:=p+q) (by omega) (L.m rfl a b))

private def dRight (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) : (L.hom x z).X n :=
  L.m (by omega) (f v rfl) a

private def dNext (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p) (t : Walk L x d) :
    v.deg+(p-1+t.deg)+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun d t => (L.hom d y).X p →
    v.deg+(p-1+t.deg)+r+1=n → (L.hom x z).X n)
    (fun a h => dRight f v a h)
    (fun b t _ a h => dMerge f v a b t h) t a

private def dScan (f : Walk.TermsAt L r) (v : Walk L y z) (t : Walk L x y) :
    v.deg+t.deg+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y t => ∀ v : Walk L y z, v.deg+t.deg+r+1=n → (L.hom x z).X n)
    (fun _ _ => 0)
    (fun a t ih v h => dOne f v a t h + dNext f v a t h +
      ih (v.append (.cons a (.nil _))) (by
        rw [Walk.deg_append,Walk.deg_cons,Walk.deg_nil];rw [Walk.deg_cons] at h;omega)) t v

def ordinaryDifferential (f : Walk.TermsAt L r) (w : Walk L x y) (h : w.deg+r=n) :
    (L.hom x y).X (n+1) :=
  twist (ar (degrees w)+1) ((L.hom x y).d n (f w h)) +
    dFront f w (congrArg (·+1) h) +
    dScan f (.nil _) w (by rw [Walk.deg_nil,zero_add,h])

private theorem unary_sign (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (t : Walk L x d) (h : v.deg+(p-1+t.deg)+r+1=n) :
    twist (signExp (r+1) (degrees v++p::degrees t)) (dOne f v a t h) =
    -Walk.inside (translate f) v a t h := by
  simp only [dOne,Walk.inside,Walk.Slot,translate,degrees_append,degrees_cons,
    neg_neg,repeatTw]
  apply twEven (ar (degrees v)+1)
  rw [walk_wt v]
  simp only [signExp,ar_append,ar_cons,gamma_append,gamma]
  ring

private theorem merge_sign (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom j d).X q) (t : Walk L x j) (h : v.deg+(p-1+(q-1+t.deg))+r+1=n) :
    twist (signExp (r+1) (degrees v++p::q::degrees t)) (dMerge f v a b t h) =
    -Walk.collapse (translate f) v a b t h := by
  simp only [dMerge,Walk.collapse,Walk.Slot,translate,degrees_append,degrees_cons,
    repeatTw,negTw]
  apply twEven (ar (degrees v)+1)
  rw [walk_wt v]
  simp only [signExp,ar_append,ar_cons,gamma_append,gamma]
  ring

private theorem right_sign (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    twist (signExp (r+1) (degrees v++[p])) (dRight f v a h) =
    -Walk.finalFace (translate f) v a h := by
  simp only [dRight,Walk.finalFace,translate,neg_neg,twL,repeatTw]
  apply congrArg (fun i => twist i _)
  rw [walk_wt v]
  simp only [signExp,ar_append,ar_cons,ar_nil,gamma_append,gamma]
  ring

private theorem next_sign (f : Walk.TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (t : Walk L x d) (h : v.deg+(p-1+t.deg)+r+1=n) :
    twist (signExp (r+1) (degrees v++p::degrees t)) (dNext f v a t h) =
    -Walk.following (translate f) v a t h := by
  cases t with
  | nil => exact right_sign f v a h
  | cons b t => exact merge_sign f v a b t h

private theorem front_sign (f : Walk.TermsAt L r) (w : Walk L x y) (h : w.deg+r+1=n) :
    twist (signExp (r+1) (degrees w)) (dFront f w h) = -Walk.front (translate f) w h := by
  cases w with
  | nil => simp [dFront,Walk.front_nil,twist]
  | @cons y z p a t =>
    simp only [dFront,Walk.front_cons,translate,degrees_cons,twist_map,repeatTw,negTw]
    apply twEven r
    simp only [signExp,ar_cons,gamma]
    ring

private theorem scan_sign (f : Walk.TermsAt L r) (v : Walk L y z) (w : Walk L x y)
    (h : v.deg+w.deg+r+1=n) :
    twist (signExp (r+1) (degrees v++degrees w)) (dScan f v w h) =
    -Walk.scan (translate f) v w h := by
  induction w with
  | nil => simp [dScan,Walk.scan_nil,twist]
  | @cons d y p a t ih =>
    have htail : (v.append (.cons a (.nil d))).deg+t.deg+r+1=n := by
      rw [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; rw [Walk.deg_cons] at h; omega
    have tail := ih (v.append (.cons a (.nil d))) htail
    simp only [degrees_append,degrees_cons,degrees_nil,List.append_assoc,List.cons_append,
      List.nil_append] at tail
    rw [dScan,Walk.scan_cons,twAdd,twAdd,degrees_cons,unary_sign,next_sign]
    change -Walk.inside (translate f) v a t h + -Walk.following (translate f) v a t h +
      twist (signExp (r+1) (degrees v++p::degrees t)) (dScan f (v.append (.cons a (.nil d))) t htail) = _
    rw [tail]
    abel

/-- The SAME ordinary Hochschild differential agrees literally with d-rhs
on every original mixed or unmixed walk, including every arity-zero object. -/
theorem ordinaryDifferential_to_actual_rhs (f : Walk.TermsAt L r) (w : Walk L x y)
    (h : w.deg+r=n) :
    twist (signExp (r+1) (degrees w)) (ordinaryDifferential f w h) =
      (L.hom x y).d n (translate f w h) - Walk.rhs (translate f) w (congrArg (·+1) h) := by
  have dh : twist (signExp (r+1) (degrees w)) (twist (ar (degrees w)+1) ((L.hom x y).d n (f w h))) =
      (L.hom x y).d n (translate f w h) := by
    rw [translate,twist_map,repeatTw]
    apply twEven (ar (degrees w)+1)
    unfold signExp
    ring
  have sc := scan_sign f (.nil y) w (n:=n+1) (by rw [Walk.deg_nil,zero_add,h])
  simp only [degrees_nil,List.nil_append] at sc
  rw [ordinaryDifferential,twAdd,twAdd,dh,front_sign,sc,Walk.rhs]
  abel

def OrdinaryClosed (P : Product L r) : Prop :=
  ∀ {x y : S} {n : ℤ} (v : Walk L x y) (h : v.deg+r=n),
    ordinaryDifferential (terms P) v h = 0

/-- No abstract Hochschild groups, panel, or unit assumption. -/
def ordinaryToWalkCycle (P : Product L r) (hP : OrdinaryClosed P) : Walk.Cycle L r where
  terms := translate (terms P)
  linear := translate_linear (terms_linear P)
  cycle := by
    intro x y n v h
    apply sub_eq_zero.mp
    rw [←ordinaryDifferential_to_actual_rhs,hP v h]
    simp [twist]

/-- Ordinary P-Q = ∂U is sent to the actual Walk homotopy, including
the empty component. Two sign reversals cancel: the witness is T(U). -/
theorem ordinaryPrimitive_to_actualCohomologous (P Q : Product L 0) (U : Product L (-1))
    (hP : OrdinaryClosed P) (hQ : OrdinaryClosed Q)
    (dU : ∀ {x y : S} {n : ℤ} (v : Walk L x y) (h : v.deg+(-1)=n),
       terms P v (n:=n+1) (by omega) - terms Q v (n:=n+1) (by omega) =
         ordinaryDifferential (terms U) v h) :
    Walk.Cohomologous (ordinaryToWalkCycle P hP) (ordinaryToWalkCycle Q hQ) := by
  refine ⟨translate (terms U),translate_linear (terms_linear U),?_⟩
  intro x y n v h
  change twist (signExp 0 (degrees v)) (terms P v _) -
    twist (signExp 0 (degrees v)) (terms Q v _) = _
  rw [←twSub,dU v h]
  exact ordinaryDifferential_to_actual_rhs (terms U) v h

open Table.Graph
variable {T : Type w'} {M : Table.{u,v,w'} k T}

/-- Read the two endpoint coefficients and the actual mixed identity
of the same product cochain, fixing the endpoints before elaborating Hom. -/
def ordinaryGraphLeft25 (F : L.Embedding M) (P : Product (glue F) 0) (i : S) :
    (L.hom i i).X 0 :=
  terms P (x:=(Sum.inl i : S ⊕ T)) (y:=Sum.inl i) (n:=0)
    (Walk.nil (L:=glue F) (Sum.inl i)) rfl

def ordinaryGraphRight25 (F : L.Embedding M) (P : Product (glue F) 0) (i : S) :
    (M.hom (F.obj i) (F.obj i)).X 0 :=
  terms P (x:=(Sum.inr (F.obj i) : S ⊕ T)) (y:=Sum.inr (F.obj i)) (n:=0)
    (Walk.nil (L:=glue F) (Sum.inr (F.obj i))) rfl

def ordinaryGraphEdge25 (F : L.Embedding M) (P : Product (glue F) 0) (i : S) :
    (M.hom (F.obj i) (F.obj i)).X (-1) :=
  terms P (x:=(Sum.inr (F.obj i) : S ⊕ T)) (y:=Sum.inl i) (n:=-1)
    (Walk.cons (L:=glue F) (p:=0) (y:=Sum.inr (F.obj i)) (seam F i).val
      (Walk.nil (L:=glue F) (Sum.inr (F.obj i)))) rfl

theorem actualGraphPhysicalOrdinarySeam25 (F : L.Embedding M)
    (P : Product (glue F) 0) (hP : OrdinaryClosed P) (i : S) :
    (M.hom (F.obj i) (F.obj i)).d (-1) (-ordinaryGraphEdge25 F P i) =
      Graph.push F i (ordinaryGraphLeft25 F P i) - ordinaryGraphRight25 F P i := by
  have e := (ordinaryToWalkCycle P hP).homotopy (seam F i)
  rw [Walk.Cycle.unary_eq] at e
  change (M.hom (F.obj i) (F.obj i)).d (-1) (-ordinaryGraphEdge25 F P i) =
    M.m (zero_add 0) (Graph.push F i (ordinaryGraphLeft25 F P i)) (M.id (F.obj i)) -
    M.m (zero_add 0) (M.id (F.obj i)) (ordinaryGraphRight25 F P i) at e
  rw [(M.unit (ordinaryGraphRight25 F P i)).1] at e
  erw [(M.unit (Graph.push F i (ordinaryGraphLeft25 F P i))).2] at e
  exact e

#print axioms terms_linear
#print axioms ordinaryDifferential_to_actual_rhs
#print axioms ordinaryToWalkCycle
#print axioms ordinaryPrimitive_to_actualCohomologous
#print axioms actualGraphPhysicalOrdinarySeam25

end HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
end
