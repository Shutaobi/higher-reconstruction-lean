import HigherReconstruction.DiagonalQuotientTower

/-!
# Simultaneous closed-point Koszul truncations and the projection to boxes

The ordered list is the list of variables z₁,…,zₘ,y₁,…,yₘ (any ordering).
At stage r the complex is the iterated signed cone of multiplication by
each Xᵢ^(r+1), i.e. the tensor with the bounded free Koszul complex.
Transition on each new generator is Xᵢ. The first-summand projection
only becomes a chain map after reducing.
-/

namespace HigherReconstruction.DiagonalTower

noncomputable section
open DiagonalPowerBoxes MvPowerSeries
universe u u' v

def includeCone {Λ : Type u} [CommRing Λ] (D : Cochain.{u,v} Λ) (a : Λ) : Chain D (cone D a) where
  app _ := LinearMap.inl _ _ _
  comm n x := by
    apply Prod.ext
    · change D.d n x + a • (0 : D.X (n+1)) = D.d n x
      rw [smul_zero, add_zero]
    · change -D.d (n+1) 0 = 0
      rw [map_zero, neg_zero]

variable {A : Type u} {J : Type u'} [CommRing A] (E : Cochain.{max u u',v} (R A J))

def koszul (r : ℕ) : List J → Cochain.{max u u',v} (R A J)
  | [] => E
  | i :: s => cone (koszul r s) ((X i : R A J)^(r+1))

def entry (r : ℕ) : (s : List J) → Chain E (koszul E r s)
  | [] => Chain.id E
  | i :: s => (includeCone (koszul E r s) ((X i : R A J)^(r+1))).comp (entry r s)

def aug0 (r : ℕ) (n : ℤ) : (s : List J) → (koszul E r s).X n →ₗ[R A J] E.X n
  | [] => LinearMap.id
  | _ :: s => (aug0 r n s).comp (LinearMap.fst _ _ _)

theorem aug0_entry (r : ℕ) (n : ℤ) (s : List J) (x : E.X n) :
    aug0 E r n s ((entry E r s).app n x) = x := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih

def restrictK (r : ℕ) : (s : List J) → Chain (koszul E (r+1) s) (koszul E r s)
  | [] => Chain.id E
  | i :: s => coneMap (restrictK r s) ((X i : R A J)^(r+1+1)) ((X i)^(r+1)) (X i)
      (pow_succ _ _)

theorem restrictK_entry (r : ℕ) (n : ℤ) (s : List J) (x : E.X n) :
    (restrictK E r s).app n ((entry E (r+1) s).app n x) = (entry E r s).app n x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    apply Prod.ext
    · exact ih
    · change (X i : R A J) • (restrictK E r s).app (n+1) 0 = 0
      rw [map_zero, smul_zero]

theorem aug0_restrictK (r : ℕ) (n : ℤ) (s : List J) (x : (koszul E (r+1) s).X n) :
    aug0 E r n s ((restrictK E r s).app n x) = aug0 E (r+1) n s x := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih x.1

def KTower (s : List J) : Tower.{max u u',v} (R A J) where
  stage r := koszul E r s
  down r := restrictK E r s

def entries (s : List J) : Aug E (KTower E s) where
  leg r := entry E r s
  compatible r n := restrictK_entry E r n s

variable [DecidableEq J]

theorem aug0_d (r : ℕ) (n : ℤ) (s : List J) (x : (koszul E r s).X n) :
    aug0 E r (n+1) s ((koszul E r s).d n x) - E.d n (aug0 E r n s x) ∈
      idealPiece E s.toFinset r (n+1) := by
  induction s with
  | nil =>
    change E.d n x - E.d n x ∈ idealPiece E _ _ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons i s ih =>
    rw [List.toFinset_cons]
    apply (cut_insert _ _ _ _).mpr
    refine ⟨aug0 E r (n+1) s x.2, ?_⟩
    change aug0 E r (n+1) s ((koszul E r s).d n x.1 + ((X i : R A J)^(r+1)) • x.2) -
      E.d n (aug0 E r n s x.1) - ((X i : R A J)^(r+1)) • aug0 E r (n+1) s x.2 ∈ _
    rw [map_add, map_smul, sub_right_comm, add_sub_cancel_right]
    exact ih x.1

def toBox (r : ℕ) (s : List J) : Chain (koszul E r s) (reduced E s.toFinset r) where
  app n := ((reduce E s.toFinset r).app n).comp (aug0 E r n s)
  comm n x := by
    rw [LinearMap.comp_apply, (reduce E s.toFinset r).comm, LinearMap.comp_apply]
    exact ((reduce_eq _ _ _ _ _ _).mpr (aug0_d E r n s x)).symm

theorem toBox_entry (r : ℕ) (n : ℤ) (s : List J) (x : E.X n) :
    (toBox E r s).app n ((entry E r s).app n x) = (reduce E s.toFinset r).app n x := by
  change (reduce E s.toFinset r).app n (aug0 E r n s ((entry E r s).app n x)) = _
  rw [aug0_entry]

theorem toBox_surj (r : ℕ) (s : List J) (n : ℤ) :
    Function.Surjective ((toBox E r s).app n) := by
  intro y
  obtain ⟨x, rfl⟩ := reduce_surj E s.toFinset r n y
  exact ⟨(entry E r s).app n x, toBox_entry E r n s x⟩

theorem toBox_comm (r : ℕ) (n : ℤ) (s : List J) (x : (koszul E (r+1) s).X n) :
    (lower E s.toFinset r).app n ((toBox E (r+1) s).app n x) =
    (toBox E r s).app n ((restrictK E r s).app n x) := by
  change (reduce E s.toFinset r).app n (aug0 E (r+1) n s x) =
    (reduce E s.toFinset r).app n (aug0 E r n s ((restrictK E r s).app n x))
  rw [aug0_restrictK]

def KToQ (s : List J) : Ladder (KTower E s) (quotients E s.toFinset) where
  leg r := toBox E r s
  comm r n := toBox_comm E r n s

#print axioms restrictK_entry
#print axioms aug0_d
#print axioms toBox_entry
#print axioms toBox_comm

end
end HigherReconstruction.DiagonalTower

