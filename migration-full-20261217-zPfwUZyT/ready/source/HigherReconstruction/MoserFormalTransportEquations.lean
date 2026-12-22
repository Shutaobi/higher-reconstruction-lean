import HigherReconstruction.MoserFormalGeneric
import HigherReconstruction.MoserFormalJetAlgebra

/-! One polynomial system for an augmented truncated-algebra transporter,
written using the actual structure constants and cyclic projection. -/

noncomputable section
namespace HigherReconstruction.Moser.MatrixSystem
open Matrix Finset Set MvPolynomial
open scoped Matrix

variable {k j c : Type*} [Field k]

structure Datum (k j c : Type*) where
  mul : j → j → j → k
  unit : j → k
  aug : j → k
  proj : Matrix c j k
  left : c → k
  velocity : c → k
  target : c → k

abbrev Coords (j c : Type*) :=
  PUnit ⊕ ((j × j) ⊕ ((j × j) ⊕ (c × c)))

abbrev Conditions (j c : Type*) :=
  (j × j) ⊕ ((j × j × j) ⊕ (j ⊕ (j ⊕ ((c × j) ⊕ c))))

def Param {S : Type*} (z : Coords j c → S) : S := z (.inl PUnit.unit)
def changeMatrix {S : Type*} (z : Coords j c → S) : Matrix j j S :=
  fun p q => z (.inr (.inl (p,q)))
def inverseMatrix {S : Type*} (z : Coords j c → S) : Matrix j j S :=
  fun p q => z (.inr (.inr (.inl (p,q))))
def cyclicMatrix {S : Type*} (z : Coords j c → S) : Matrix c c S :=
  fun p q => z (.inr (.inr (.inr (p,q))))

def coordinates {S : Type*} (t : S) (G H : Matrix j j S) (U : Matrix c c S) : Coords j c → S
  | .inl _ => t
  | .inr (.inl (p,q)) => G p q
  | .inr (.inr (.inl (p,q))) => H p q
  | .inr (.inr (.inr (p,q))) => U p q

variable [Fintype j] [DecidableEq j] [Fintype c]

def lhs {S : Type*} [CommRing S] (f : k →+* S)
    (d : Datum k j c) (z : Coords j c → S) : Conditions j c → S
  | .inl (i,m) => (changeMatrix z * inverseMatrix z) i m
  | .inr (.inl (i,p,q)) => (changeMatrix z *ᵥ (fun m => f (d.mul p q m))) i
  | .inr (.inr (.inl i)) => (changeMatrix z *ᵥ (fun m => f (d.unit m))) i
  | .inr (.inr (.inr (.inl q))) => ∑ p, f (d.aug p) * changeMatrix z p q
  | .inr (.inr (.inr (.inr (.inl (a,q))))) => ((d.proj.map f) * changeMatrix z) a q
  | .inr (.inr (.inr (.inr (.inr a)))) =>
    (cyclicMatrix z *ᵥ (fun i => f (d.left i) + z (.inl PUnit.unit) * f (d.velocity i))) a

def rhs {S : Type*} [CommRing S] (f : k →+* S)
    (d : Datum k j c) (z : Coords j c → S) : Conditions j c → S
  | .inl (i,m) => (1 : Matrix j j S) i m
  | .inr (.inl (i,p,q)) => ∑ u, ∑ v, changeMatrix z u p * changeMatrix z v q * f (d.mul u v i)
  | .inr (.inr (.inl i)) => f (d.unit i)
  | .inr (.inr (.inr (.inl q))) => f (d.aug q)
  | .inr (.inr (.inr (.inr (.inl (a,q))))) => (cyclicMatrix z * (d.proj.map f)) a q
  | .inr (.inr (.inr (.inr (.inr a)))) => f (d.target a)

omit [DecidableEq j] in
theorem lhs_map {S T : Type*} [CommRing S] [CommRing T] (f : k →+* S) (g : S →+* T)
    (d : Datum k j c) (z : Coords j c → S) (e : Conditions j c) :
    g (lhs f d z e) = lhs (g.comp f) d (g ∘ z) e := by
  rcases e with (⟨i,m⟩ | ⟨i,p,q⟩ | i | q | ⟨a,q⟩ | a) <;>
    simp [lhs, Matrix.mul_apply, Matrix.mulVec, dotProduct, changeMatrix, inverseMatrix,
      cyclicMatrix, Matrix.map_apply]

theorem rhs_map {S T : Type*} [CommRing S] [CommRing T] (f : k →+* S) (g : S →+* T)
    (d : Datum k j c) (z : Coords j c → S) (e : Conditions j c) :
    g (rhs f d z e) = rhs (g.comp f) d (g ∘ z) e := by
  rcases e with (⟨i,m⟩ | ⟨i,p,q⟩ | i | q | ⟨a,q⟩ | a)
  · by_cases h : i=m <;> simp [rhs, Matrix.one_apply, h]
  all_goals simp [rhs, Matrix.mul_apply, changeMatrix, cyclicMatrix, Matrix.map_apply]

def polynomial (d : Datum k j c) (e : Conditions j c) : MvPolynomial (Coords j c) k :=
  lhs C d X e - rhs C d X e

def equations (d : Datum k j c) : Set (MvPolynomial (Coords j c) k) := Set.range (polynomial d)

theorem eval_polynomial {S : Type*} [CommRing S] [Algebra k S]
    (d : Datum k j c) (z : Coords j c → S) (e : Conditions j c) :
    aeval z (polynomial d e) = lhs (algebraMap k S) d z e - rhs (algebraMap k S) d z e := by
  have a : (aeval (R:=k) z).toRingHom.comp C = algebraMap k S := by ext; simp
  have z' : (aeval (R:=k) z).toRingHom ∘ X = z := by funext i; simp
  unfold polynomial
  rw [map_sub]
  change (aeval (R:=k) z).toRingHom (lhs C d X e) -
    (aeval (R:=k) z).toRingHom (rhs C d X e) = _
  rw [lhs_map, rhs_map, a, z']

theorem equations_iff {S : Type*} [CommRing S] [Algebra k S]
    (d : Datum k j c) (z : Coords j c → S) :
    (∀ p ∈ equations d, aeval z p = 0) ↔ ∀ e, lhs (algebraMap k S) d z e = rhs (algebraMap k S) d z e := by
  constructor
  · intro h e
    exact sub_eq_zero.mp (eval_polynomial d z e ▸ h _ ⟨e,rfl⟩)
  · rintro h _ ⟨e,rfl⟩
    rw [eval_polynomial, h e, sub_self]

#print axioms equations_iff
end HigherReconstruction.Moser.MatrixSystem
