import HigherReconstruction.MoserJetLinearPart

/-!
# The invertibility criterion on the actual cotangent space

At the cutoff <2 there is one scalar slot and one homogeneous linear
slot. Augmented unital substitution fixes the scalar slot, so it is
invertible precisely when its linear map of the second slot is.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

abbrev FirstPiece (k X : Type*) [Field k] := ↥(homogeneous k (fun _ : X => 1) 1)

def firstProjection (k X : Type*) [Field k] : JetVec k X 2 →ₗ[k] FirstPiece k X where
  toFun P := ⟨P.val 1, P.property 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def firstIncl (k X : Type*) [Field k] : FirstPiece k X →ₗ[k] JetVec k X 2 where
  toFun p := trunc 2 ⟨put 1 p.val, put_graded p.property⟩
  map_add' p q := by
    apply Subtype.ext
    funext d
    change put 1 (p.val+q.val) d.val = (put 1 p.val + put 1 q.val) d.val
    exact congrFun (put_add 1 p.val q.val) d.val
  map_smul' a p := by
    apply Subtype.ext
    funext d
    change put 1 (a • p.val) d.val = (a • put 1 p.val) d.val
    exact congrFun (put_smul 1 a p.val) d.val

def zerothCoeff (P : JetVec k X 2) : k := P.val 0 []

def constantJet (a : k) : JetVec k X 2 := jScale a (trunc 2 fUnit)

def joinTwo (a : k) (p : FirstPiece k X) : JetVec k X 2 :=
  jAdd (constantJet a) (firstIncl k X p)

@[simp] theorem firstProjection_const (a : k) :
    firstProjection k X (constantJet (X := X) a) = 0 := by
  apply Subtype.ext
  change a • put 0 (word k ([] : List X)) 1 = 0
  simp

@[simp] theorem firstProjection_incl (p : FirstPiece k X) :
    firstProjection k X (firstIncl k X p) = p := by
  apply Subtype.ext
  change put 1 p.val 1 = p.val
  simp

@[simp] theorem zeroth_join (a : k) (p : FirstPiece k X) :
    zerothCoeff (joinTwo a p) = a := by
  change (a • put 0 (word k ([] : List X)) 0 + put 1 p.val 0) [] = a
  simp [word]

@[simp] theorem first_join (a : k) (p : FirstPiece k X) :
    firstProjection k X (joinTwo a p) = p := by
  change firstProjection k X (constantJet a + firstIncl k X p) = p
  rw [map_add, firstProjection_const, firstProjection_incl, zero_add]

theorem zero_slot (P : JetVec k X 2) : P.val 0 = zerothCoeff P • word k [] := by
  apply Finsupp.ext
  intro u
  cases u with
  | nil => simp [zerothCoeff, word]
  | cons x u =>
    rw [homogeneous_support (P.property 0) (by simp [unitWeight])]
    simp [word]

theorem join_complete (P : JetVec k X 2) :
    joinTwo (zerothCoeff P) (firstProjection k X P) = P := by
  apply Subtype.ext
  funext d
  cases d using Fin.cases with
  | zero =>
    change zerothCoeff P • put 0 (word k []) 0 + put 1 (P.val 1) 0 = P.val 0
    simp [zero_slot P]
  | succ i =>
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    change zerothCoeff P • put 0 (word k []) 1 + put 1 (P.val 1) 1 = P.val 1
    simp

def splitTwo (k X : Type*) [Field k] : JetVec k X 2 ≃ k × FirstPiece k X where
  toFun P := (zerothCoeff P, firstProjection k X P)
  invFun v := joinTwo v.1 v.2
  left_inv := join_complete
  right_inv v := Prod.ext (zeroth_join v.1 v.2) (first_join v.1 v.2)

namespace JetEndo

/-- The degree-one map of the chosen homomorphism in generator coordinates. -/
def firstPart (F : JetEndo k X 2) : Module.End k (FirstPiece k X) :=
  (firstProjection k X).comp (F.linear.comp (firstIncl k X))

theorem coordinates (F : JetEndo k X 2) (P : JetVec k X 2) :
    splitTwo k X (F.run P) = (zerothCoeff P, F.firstPart (firstProjection k X P)) := by
  apply Prod.ext
  · exact congrArg (fun J : WordJet k X 1 => J.val 0 []) (F.aug (by decide) P)
  · change firstProjection k X (F.run P) =
      firstProjection k X (F.run (firstIncl k X (firstProjection k X P)))
    have e := congrArg F.run (join_complete P)
    unfold joinTwo at e
    rw [F.add] at e
    have ec (a : k) : F.run (constantJet a) = constantJet a := by
      unfold constantJet
      rw [F.smul, F.one]
    rw [ec] at e
    rw [← e]
    change firstProjection k X
      (constantJet (zerothCoeff P) + F.run (firstIncl k X (firstProjection k X P))) = _
    rw [map_add, firstProjection_const, zero_add]

theorem bijective_iff_first (F : JetEndo k X 2) :
    Function.Bijective F.run ↔ Function.Bijective F.firstPart := by
  constructor
  · intro hF
    constructor
    · intro p q e
      have h : F.run (joinTwo 0 p) = F.run (joinTwo 0 q) := by
        apply (splitTwo k X).injective
        rw [F.coordinates, F.coordinates, zeroth_join, zeroth_join, first_join, first_join, e]
      exact (first_join 0 p).symm.trans ((congrArg (firstProjection k X) (hF.injective h)).trans (first_join 0 q))
    · intro q
      obtain ⟨P,e⟩ := hF.surjective (joinTwo 0 q)
      refine ⟨firstProjection k X P, ?_⟩
      have h := congrArg (splitTwo k X) e
      rw [F.coordinates] at h
      change F.firstPart (firstProjection k X P) = _
      exact (congrArg Prod.snd h).trans (first_join 0 q)
  · intro hF
    constructor
    · intro P Q e
      apply (splitTwo k X).injective
      have h := congrArg (splitTwo k X) e
      rw [F.coordinates, F.coordinates] at h
      change (zerothCoeff P, firstProjection k X P) = (zerothCoeff Q, firstProjection k X Q)
      have e₀ : zerothCoeff P = zerothCoeff Q := congrArg Prod.fst h
      exact Prod.ext e₀ (hF.injective (congrArg Prod.snd h))
    · intro Q
      obtain ⟨p,e⟩ := hF.surjective (firstProjection k X Q)
      refine ⟨joinTwo (zerothCoeff Q) p, (splitTwo k X).injective ?_⟩
      rw [F.coordinates, zeroth_join, first_join, e]
      rfl

/-- Full jet automorphism iff its action on the genuine degree-one
subspace is bijective. No finiteness of the alphabet is assumed. -/
theorem bijective_iff_linearPart {n : ℕ} (F : JetEndo k X n) (h : 2 ≤ n) :
    Function.Bijective F.run ↔ Function.Bijective (F.cut h).firstPart :=
  (F.bijective_iff_cut_two h).trans (F.cut h).bijective_iff_first

end JetEndo

/-- An actual construction of a high-jet automorphism from invertible
degree-one data for its prescribed generator images. -/
def substAut {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) (h : 2 ≤ n)
    (b : Function.Bijective ((JetEndo.ofAssign hA).cut h).firstPart) : JetAut k X n :=
  ⟨JetEndo.ofAssign hA, ((JetEndo.ofAssign hA).bijective_iff_linearPart h).mpr b⟩

#print axioms splitTwo
#print axioms JetEndo.coordinates
#print axioms JetEndo.bijective_iff_first
#print axioms JetEndo.bijective_iff_linearPart
#print axioms substAut

end HigherReconstruction.Moser.InverseLimit

