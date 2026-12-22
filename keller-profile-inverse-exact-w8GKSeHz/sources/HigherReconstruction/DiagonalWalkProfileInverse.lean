import HigherReconstruction.DiagonalWalkDegreeProfile

/-! # Reify the original word, and fix the inverse of its profile grouping -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z b c : S} {n : ℕ} {p : ℤ}

set_option maxHeartbeats 560000

structure Entry (L : Table.{u,v,w} k S) (x y : S) where
  length : ℕ
  shape : DegreeProfile S x y length
  values : Input L shape

def Entry.empty (x : S) : Entry L x x :=
  ⟨0,.nil,fun i => Fin.elim0 i⟩

def Entry.push (a : (Table.hom L y z).X p) (s : Entry L x y) : Entry L x z where
  length := s.length+1
  shape := .cons p s.shape
  values := Fin.cons (α:=fun i => (factor L (.cons (z:=z) p s.shape) i : Type v)) a s.values

def Entry.word (s : Entry L x y) : Walk L x y := eval L s.shape s.values

@[simp] theorem Entry.word_push (a : (Table.hom L y z).X p) (s : Entry L x y) :
    (Entry.push a s).word = .cons a s.word :=
  eval_cons L p s.shape a s.values

def reify (u : Walk L x y) : Entry L x y :=
  Walk.rec (motive:=fun y _ => Entry L x y) (Entry.empty x)
    (fun a _ ih => Entry.push a ih) u

@[simp] theorem reify_cons (a : (Table.hom L y z).X p) (u : Walk L x y) :
    reify (.cons a u) = Entry.push a (reify u) := rfl

theorem reify_word (s : DegreeProfile S x y n) :
    ∀ a : Input L s, reify (eval L s a) = ⟨n,s,a⟩ := by
  induction s with
  | nil =>
    intro a
    have h : a = (fun i : Fin 0 => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    subst a
    rfl
  | cons p s ih =>
    intro a
    refine Fin.consCases (fun head tail => ?_) a
    rw [eval_cons,reify_cons]
    exact congrArg (fun E => Entry.push head E) (ih tail)

theorem word_reify (u : Walk L x y) : (reify u).word = u := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [reify_cons, Entry.word_push, ih]

/-- For fixed actual prefix and suffix the realized profile is
independent of the variable arrow, which is exactly a single coordinate
update of a literal tuple. -/
theorem slot_reifies (v₀ : Walk L c y) (u₀ : Walk L x b) (p : ℤ) :
    ∃ (n : ℕ) (s : DegreeProfile S x y n) (a : Input L s) (i : Fin n)
      (e : (Table.hom L b c).X p ≃ₗ[k] (factor L s i : Type v)),
      ∀ m, reify (v₀.append (.cons (p:=p) m u₀)) =
        ⟨n,s,Function.update a i (e m)⟩ := by
  induction v₀ with
  | nil =>
    let tu := reify u₀
    let s : DegreeProfile S x c (tu.length+1) := .cons p tu.shape
    let a : Input L s := Fin.cons (α:=fun i => (factor L s i : Type v)) 0 tu.values
    refine ⟨_,s,a,0,LinearEquiv.refl k _,?_⟩
    intro m
    change Entry.push m tu = ⟨tu.length+1,.cons p tu.shape,
      Function.update (Fin.cons (α:=fun i =>
        (factor L (.cons (z:=c) p tu.shape) i : Type v)) 0 tu.values) 0 m⟩
    simp only [Fin.update_cons_zero, Entry.push]
  | @cons y z q f v₀ ih =>
    obtain ⟨n,s,a,i,e,he⟩ := ih
    let s' : DegreeProfile S x z (n+1) := .cons q s
    let a' : Input L s' := Fin.cons (α:=fun j => (factor L s' j : Type v)) f a
    refine ⟨n+1,s',a',i.succ,e,?_⟩
    intro m
    rw [Walk.append_cons, reify_cons, he]
    change Entry.push f ⟨n,s,Function.update a i (e m)⟩ =
      ⟨n+1,.cons q s,Function.update
        (Fin.cons (α:=fun j => (factor L (.cons (z:=z) q s) j : Type v)) f a) i.succ (e m)⟩
    simp only [← Fin.cons_update, Entry.push]

#print axioms reify_word
#print axioms word_reify
#print axioms slot_reifies
end HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile
end
