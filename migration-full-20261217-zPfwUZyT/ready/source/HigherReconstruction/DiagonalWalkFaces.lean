import HigherReconstruction.DiagonalWalkCoeffs
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Walk
variable {p q r s n : ℤ} {x y z d u₀ v₀ : S} {A : L.Embedding M}
set_option maxHeartbeats 1100000


/-! Signed Hochschild differential. The coefficient of a monomial of
suspended degree d in a cochain of degree r has degree d+r. The bar
derivation sends sa to −s(da) and (sa,sb) to (−1)^(|a|−1)s(ab). -/
variable (f : TermsAt L r)

/-- Multiply on the left by the first arrow of a nonempty word. -/
def front (u : Walk L x y) : u.deg+r+1=n → (L.hom x y).X n :=
  Walk.rec (motive:=fun y v => v.deg+r+1=n → (L.hom x y).X n)
    (fun _ => 0)
    (fun {_ _ p} a v _ h =>
      twist (r*(p-1)) (L.m (by rw [deg_cons] at h;omega) a (f v rfl))) u

/-- Differentiate one letter, crossing the entire prefix. -/
def inside (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg + (p-1+u.deg) + r + 1 = n) :
    (L.hom x z).X n :=
  -twist (v.deg+r) (Slot f v u (by omega) ((L.hom d y).d p a))

/-- Multiply two adjacent arrows. -/
def collapse (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom u₀ d).X q) (u : Walk L x u₀)
    (h : v.deg + (p-1+(q-1+u.deg)) + r + 1 = n) : (L.hom x z).X n :=
  twist (v.deg+r+(p-1)) (Slot f v u (p:=p+q) (by omega) (L.m rfl a b))

/-- Last arrow: multiply the output on the right, not a bar face. -/
def finalFace (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg + (p-1+0) + r + 1 = n) : (L.hom x z).X n :=
  -twist (v.deg+r) (L.m (by omega) (f v rfl) a)

def following (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d) :
    v.deg + (p-1+u.deg) + r + 1 = n → (L.hom x z).X n :=
  Walk.rec (motive:=fun d u => (L.hom d y).X p →
    v.deg + (p-1+u.deg) + r + 1 = n → (L.hom x z).X n)
    (fun a h => finalFace f v a h)
    (fun b u _ a h => collapse f v a b u h) u a

/-- The recursive scan retains the true prefix. Its contribution
at a slot is a unary face and either a binary face or the last
outer face. Thus a word of length m>0 contributes m+(m−1)+2 terms
including the independent first outer face. -/
def scan (v : Walk L y z) (u : Walk L x y) : v.deg+u.deg+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y u => ∀ v : Walk L y z, v.deg+u.deg+r+1=n → (L.hom x z).X n)
    (fun _ _ => 0)
    (fun a u ih v h => inside f v a u h + following f v a u h +
      ih (v.append (cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h;omega))
    u v

def rhs (u : Walk L x y) (h : u.deg+r+1=n) : (L.hom x y).X n :=
  front f u h + scan f (.nil _) u (by rw [deg_nil,zero_add,h])

def Closed : Prop := ∀ {x y : S} {n : ℤ} (u : Walk L x y) (h : u.deg+r=n),
  (L.hom x y).d n (f u h) = rhs f u (congrArg (·+1) h)

#print axioms front
#print axioms scan
#print axioms Closed
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
