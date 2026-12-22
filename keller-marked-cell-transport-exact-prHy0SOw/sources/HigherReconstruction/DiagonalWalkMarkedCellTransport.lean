import HigherReconstruction.DiagonalWalkColoredBarCells

/-! Degree-only transport for the native ordered marked cell list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t c : S} {p q l m m' j j' n r : ℤ}

/-- Transport only the degree index; no cell, exponent, or list order changes. -/
def transportCells (e : m=m') (cs : List (ColoredBar.Cell L x d m)) :
    List (ColoredBar.Cell L x d m') :=
  Eq.mp (congrArg (fun i => List (ColoredBar.Cell L x d i)) e) cs

theorem transportCells_read (f : TermsAt L r) (v : Walk L d z)
    (e : m=m') (cs : List (ColoredBar.Cell L x d m))
    (h : v.deg+m+r=n) (h' : v.deg+m'+r=n) :
    (transportCells e cs).map (fun b => ColoredBar.read f v (v.deg+r) b h') =
      cs.map (fun b => ColoredBar.read f v (v.deg+r) b h) := by
  cases e
  rfl

theorem transportCells_prepend_read (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (e : m=m') (e' : j=j')
    (cs : List (ColoredBar.Cell L x d m))
    (hp : p-1+m=j) (hp' : p-1+m'=j')
    (h : v.deg+j+r=n) (h' : v.deg+j'+r=n) :
    ((transportCells e cs).map (ColoredBar.Cell.prepend a hp')).map
        (fun b => ColoredBar.read f v (v.deg+r) b h') =
      (cs.map (ColoredBar.Cell.prepend a hp)).map
        (fun b => ColoredBar.read f v (v.deg+r) b h) := by
  cases e
  cases e'
  rfl

/-- Unlike cons, the fixed left append changes the degree propositionally.
Normalize its actual suffix without replacing the word. -/
theorem marked_suffix_degree (b : (Table.hom L c d).X q)
    (left : Walk L t c) (a : (Table.hom L y t).X l) (u : Walk L x y) :
    ((Walk.cons b (left.append (.cons a u))).deg+1) =
      (q-1+(left.deg+(l-1+u.deg)))+1 := by
  rw [deg_cons,deg_append,deg_cons]

/-- Read the same literal bCells list after transporting its proven
append degree. No sign, label, or list position is changed. -/
theorem marked_suffix_read_normalized (f : TermsAt L r) (v : Walk L d z)
    (b : (Table.hom L c d).X q) (left : Walk L t c)
    (a : (Table.hom L y t).X l) (u : Walk L x y)
    (h : v.deg+((Walk.cons b (left.append (.cons a u))).deg+1)+r=n)
    (h' : v.deg+((q-1+(left.deg+(l-1+u.deg)))+1)+r=n) :
    (transportCells (marked_suffix_degree b left a u)
      (ColoredBar.bCells (.cons b (left.append (.cons a u))))).map
        (fun cell => ColoredBar.read f v (v.deg+r) cell h') =
    (ColoredBar.bCells (.cons b (left.append (.cons a u)))).map
        (fun cell => ColoredBar.read f v (v.deg+r) cell h) :=
  transportCells_read f v (marked_suffix_degree b left a u) _ h h'

#print axioms transportCells_read
#print axioms transportCells_prepend_read
#print axioms marked_suffix_degree
#print axioms marked_suffix_read_normalized
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
