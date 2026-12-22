import HigherReconstruction.DiagonalWalkRecursion

/-! # Linearity of the actual signed right-hand side on a fixed word

The input word is held fixed; only the homogeneous cochain coefficients
vary. The front face and the prefix-retaining scan are the existing
signed operations on the literal all-object table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

open HigherReconstruction.DiagonalWeights (twist)

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {r n p q : ℤ}
  {x y z d t : S}

set_option maxHeartbeats 750000

abbrev coeffAdd (f g : TermsAt L r) : TermsAt L r :=
  fun {_ _ _} w h => f w h + g w h

abbrev coeffScale (c : k) (f : TermsAt L r) : TermsAt L r :=
  fun {_ _ _} w h => c • f w h

abbrev coeffZero : TermsAt L r := fun {_ _ _} _ _ => 0

private theorem rhsTwist_add {V : Type*} [AddCommGroup V]
    (a : ℤ) (s t : V) : twist a (s + t) = twist a s + twist a t := by
  unfold twist
  split <;> simp only [neg_add]

private theorem rhsTwist_smul {V : Type*} [AddCommGroup V] [Module k V]
    (a : ℤ) (c : k) (s : V) : twist a (c • s) = c • twist a s := by
  unfold twist
  split <;> simp only [smul_neg]

private theorem front_coeffAdd (f g : TermsAt L r) (u : Walk L x y)
    (h : u.deg + r + 1 = n) :
    front (coeffAdd f g) u h = front f u h + front g u h := by
  cases u with
  | nil => simp only [front_nil, zero_add]
  | cons a u => simp only [front_cons, coeffAdd, map_add, rhsTwist_add]

private theorem front_coeffScale (c : k) (f : TermsAt L r) (u : Walk L x y)
    (h : u.deg + r + 1 = n) :
    front (coeffScale c f) u h = c • front f u h := by
  cases u with
  | nil => simp only [front_nil, smul_zero]
  | cons a u => simp only [front_cons, coeffScale, map_smul, rhsTwist_smul]

private theorem following_coeffAdd (f g : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (u : Walk L x d)
    (h : v.deg + (p - 1 + u.deg) + r + 1 = n) :
    following (coeffAdd f g) v a u h = following f v a u h + following g v a u h := by
  cases u with
  | nil =>
    simp only [following_nil, finalFace, coeffAdd, map_add, LinearMap.add_apply,
      rhsTwist_add, neg_add]
  | cons b u =>
    simp only [following_cons, collapse, Slot, coeffAdd, rhsTwist_add]

private theorem following_coeffScale (c : k) (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (u : Walk L x d)
    (h : v.deg + (p - 1 + u.deg) + r + 1 = n) :
    following (coeffScale c f) v a u h = c • following f v a u h := by
  cases u with
  | nil =>
    simp only [following_nil, finalFace, coeffScale, map_smul, LinearMap.smul_apply,
      rhsTwist_smul, smul_neg]
  | cons b u =>
    simp only [following_cons, collapse, Slot, coeffScale, rhsTwist_smul]

private theorem inside_coeffAdd (f g : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (u : Walk L x d)
    (h : v.deg + (p - 1 + u.deg) + r + 1 = n) :
    inside (coeffAdd f g) v a u h = inside f v a u h + inside g v a u h := by
  simp only [inside, Slot, coeffAdd, rhsTwist_add, neg_add]

private theorem inside_coeffScale (c : k) (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (u : Walk L x d)
    (h : v.deg + (p - 1 + u.deg) + r + 1 = n) :
    inside (coeffScale c f) v a u h = c • inside f v a u h := by
  simp only [inside, Slot, coeffScale, rhsTwist_smul, smul_neg]

private theorem scan_coeffAdd (f g : TermsAt L r) (v : Walk L y z)
    (u : Walk L x y) (h : v.deg + u.deg + r + 1 = n) :
    scan (coeffAdd f g) v u h = scan f v u h + scan g v u h := by
  induction u with
  | nil => simp only [scan_nil, zero_add]
  | cons a u ih =>
    simp only [scan_cons, inside_coeffAdd, following_coeffAdd, ih]
    abel

private theorem scan_coeffScale (c : k) (f : TermsAt L r) (v : Walk L y z)
    (u : Walk L x y) (h : v.deg + u.deg + r + 1 = n) :
    scan (coeffScale c f) v u h = c • scan f v u h := by
  induction u with
  | nil => simp only [scan_nil, smul_zero]
  | cons a u ih =>
    simp only [scan_cons, inside_coeffScale, following_coeffScale, ih, smul_add]

theorem rhs_coeffAdd (f g : TermsAt L r) (u : Walk L x y)
    (h : u.deg + r + 1 = n) :
    rhs (coeffAdd f g) u h = rhs f u h + rhs g u h := by
  simp only [rhs, front_coeffAdd, scan_coeffAdd]
  abel

theorem rhs_coeffScale (c : k) (f : TermsAt L r) (u : Walk L x y)
    (h : u.deg + r + 1 = n) :
    rhs (coeffScale c f) u h = c • rhs f u h := by
  simp only [rhs, front_coeffScale, scan_coeffScale, smul_add]

theorem rhs_coeffZero (u : Walk L x y) (h : u.deg + r + 1 = n) :
    rhs (coeffZero (L:=L) (r:=r)) u h = 0 := by
  let z : TermsAt L r := coeffZero
  let a : TermsAt L r := coeffScale (0 : k) z
  have hz : @Eq (TermsAt L r) (@a) (@z) := by
    funext x y n w e
    exact zero_smul k _
  have ha : rhs a u h = 0 := by
    change rhs (coeffScale (0 : k) z) u h = 0
    rw [rhs_coeffScale, zero_smul]
  exact (congrArg (fun f : TermsAt L r => rhs f u h) hz).symm.trans ha

#print axioms rhs_coeffAdd
#print axioms rhs_coeffScale
#print axioms rhs_coeffZero
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
