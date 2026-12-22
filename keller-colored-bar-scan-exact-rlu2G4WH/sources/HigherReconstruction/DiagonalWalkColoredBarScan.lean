import HigherReconstruction.DiagonalWalkColoredBarCells

/-! # The actual colored bar insertion recovers the signed scan

The independent finite b₁/b₂ list evaluates to the internal part of
the existing differential. The last outer term is determined by the
actual final arrow of the scanned suffix. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.ColoredBar

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p q m n r : ℤ}

set_option maxHeartbeats 660000

def readList (f : TermsAt L r) (v : Walk L y z) (offset : ℤ)
    (ls : List (Cell L x y m)) (h : v.deg+m+r=n) : (Table.hom L x z).X n :=
  (ls.map (fun b => read f v offset b h)).sum

theorem readList_nil (f : TermsAt L r) (v : Walk L y z) (offset : ℤ)
    (h : v.deg+m+r=n) : readList (x:=x) f v offset [] h = 0 := rfl

theorem readList_cons (f : TermsAt L r) (v : Walk L y z) (offset : ℤ)
    (b : Cell L x y m) (ls : List (Cell L x y m)) (h : v.deg+m+r=n) :
    readList f v offset (b::ls) h = read f v offset b h + readList f v offset ls h := rfl

theorem readList_append (f : TermsAt L r) (v : Walk L y z) (offset : ℤ)
    (al bl : List (Cell L x y m)) (h : v.deg+m+r=n) :
    readList f v offset (al++bl) h = readList f v offset al h + readList f v offset bl h := by
  simp only [readList,List.map_append,List.sum_append]

theorem readList_prepend (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (h₀ : p-1+m=q) (ls : List (Cell L x d m)) (h : v.deg+q+r=n) :
    readList f v (v.deg+r) (ls.map (Cell.prepend a h₀)) h =
    readList f (v.append (.cons a (.nil d))) ((v.append (.cons a (.nil d))).deg+r) ls
      (by rw [deg_append,deg_cons,deg_nil]; omega) := by
  induction ls with
  | nil => rfl
  | cons b ls ih => simp only [List.map_cons,readList_cons,read_prepend,ih]

theorem readHeadPair_nil (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L x y).X p)
    (h : v.deg+((Walk.cons a (.nil x)).deg+1)+r=n) :
    readList f v (v.deg+r) (headPair a (.nil x)) h = 0 := rfl

theorem readHeadPair_cons (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (b : (Table.hom L t d).X q) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    readList f v (v.deg+r) (headPair a (.cons b u)) (by rw [deg_cons,deg_cons]; omega) =
      collapse f v a b u h := by
  change read f v (v.deg+r) (product a b u) _ + 0 = _
  rw [add_zero,read_product]

theorem readBCells_cons (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    readList f v (v.deg+r) (bCells (.cons a u)) (by rw [deg_cons]; omega) =
      inside f v a u h +
      readList f v (v.deg+r) (headPair a u) (by rw [deg_cons]; omega) +
      readList f (v.append (.cons a (.nil d))) ((v.append (.cons a (.nil d))).deg+r)
        (bCells u) (by rw [deg_append,deg_cons,deg_nil]; omega) := by
  rw [bCells_cons,readList_cons,readList_append,read_derivative f v a u h,readList_prepend]
  exact (add_assoc _ _ _).symm

def terminal (f : TermsAt L r) (v : Walk L y z) (u : Walk L x y) :
    v.deg+u.deg+r+1=n → (Table.hom L x z).X n :=
  Walk.rec (motive:=fun y u => ∀ v : Walk L y z, v.deg+u.deg+r+1=n → (Table.hom L x z).X n)
    (fun _ _ => 0)
    (fun a u ih v h => by
      cases u with
      | nil => exact finalFace f v a h
      | cons b u =>
        exact ih (v.append (.cons a (.nil _)))
          (by rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h; omega))
    u v

theorem terminal_nil (f : TermsAt L r) (v : Walk L x z) (h : v.deg+0+r+1=n) :
    terminal f v (.nil x) h = 0 := rfl

theorem terminal_cons_nil (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    terminal f v (.cons a (.nil x)) h = finalFace f v a h := rfl

theorem terminal_cons_cons (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (b : (Table.hom L t d).X q) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    terminal f v (.cons a (.cons b u)) h =
    terminal f (v.append (.cons a (.nil d))) (.cons b u)
      (by rw [deg_append,deg_cons,deg_nil,deg_cons]; omega) := rfl

/-- Every actual colored word, with no unit normalization and
no distinction among its object labels. -/
theorem scan_eq_inputBar (f : TermsAt L r) (v : Walk L y z) (u : Walk L x y)
    (h : v.deg+u.deg+r+1=n) :
    scan f v u h =
    readList f v (v.deg+r) (bCells u) (by omega) + terminal f v u h := by
  induction u with
  | nil => rw [scan_nil,bCells_nil,readList_nil,terminal_nil,zero_add]
  | cons a u ih =>
    cases u with
    | nil =>
      rw [readBCells_cons (n:=n) f v a (.nil _) (by simpa only [deg_cons] using h)]
      simp only [scan_cons,following_nil,scan_nil,add_zero,readHeadPair_nil,
        bCells_nil,readList_nil,terminal_cons_nil]
    | cons b u =>
      rw [readBCells_cons (n:=n) f v a (.cons b u) (by simpa only [deg_cons] using h)]
      rw [readHeadPair_cons (n:=n) f v a b u (by simpa only [deg_cons] using h)]
      simp only [scan_cons,following_cons,ih,terminal_cons_cons,add_assoc]

/-- The suspended commutator coefficient: the independent finite input
sum and the two outer b₂ cuts, followed by the b₁ term at the output. -/
def projectedComm (f : TermsAt L r) (u : Walk L x y) (h : u.deg+r=n) :
    (Table.hom L x y).X (n+1) :=
  (front f u (congrArg (·+1) h) +
    readList f (.nil y) ((Walk.nil (L:=L) y).deg+r) (bCells u) (by rw [deg_nil]; change 0+(u.deg+1)+r=n+1; omega) +
    terminal f (.nil y) u (by rw [deg_nil,zero_add,h])) -
    (Table.hom L x y).d n (f u h)

/-- Native boundary witnesses use the global negative of this
commutator coefficient. -/
theorem projectedComm_read (f : TermsAt L r) (u : Walk L x y) (h : u.deg+r=n) :
    projectedComm f u h = rhs f u (congrArg (·+1) h) -
      (Table.hom L x y).d n (f u h) := by
  rw [projectedComm,rhs,scan_eq_inputBar,add_assoc]

#print axioms readList_prepend
#print axioms readBCells_cons
#print axioms terminal_cons_cons
#print axioms scan_eq_inputBar
#print axioms projectedComm_read
end HigherReconstruction.PointRecovery.Morita.Table.Walk.ColoredBar
end
