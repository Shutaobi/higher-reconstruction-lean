import HigherReconstruction.DiagonalTowerComplex

/-!
# Increasing one exponent: the actual cone triangle

For arbitrary E (including previous Koszul factors), write K(a)=Cone(a).
The map K(a) → K(ba) is (b,id). The cone of this map retracts onto
K(b), with explicit section and contracting homotopy on the complement.
In particular the construction works integrally and in every degree.
-/

namespace HigherReconstruction.DiagonalTriangle
noncomputable section
open DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] {D E : Cochain.{u,v} Λ}

def mappingCone (f : Chain D E) : Cochain.{u,v} Λ where
  X n := E.X n × D.X (n+1)
  d n := ((E.d n).comp (LinearMap.fst _ _ _) +
    (f.app (n+1)).comp (LinearMap.snd _ _ _)).prod
    (-((D.d (n+1)).comp (LinearMap.snd _ _ _)))
  dd n x := by
    apply Prod.ext
    · change E.d (n+1) (E.d n x.1 + f.app (n+1) x.2) + f.app (n+1+1) (-D.d (n+1) x.2) = 0
      rw [map_add,E.dd,f.comm,map_neg,zero_add,add_neg_cancel]
    · change -D.d (n+1+1) (-D.d (n+1) x.2) = 0
      rw [map_neg,D.dd,neg_zero,neg_zero]

variable (E : Cochain.{u,v} Λ) (a b : Λ)

def grow : Chain (cone E a) (cone E (b*a)) where
  app _ := (b • LinearMap.fst _ _ _).prod (LinearMap.snd _ _ _)
  comm n x := by
    apply Prod.ext
    · change E.d n (b • x.1) + (b*a) • x.2 = b • (E.d n x.1 + a • x.2)
      rw [map_smul,mul_smul,smul_add]
    · rfl

abbrev total := mappingCone (grow E a b)

def retract : Chain (total E a b) (cone E b) where
  app n := let p := LinearMap.fst Λ (E.X n) (E.X (n+1))
           let q := LinearMap.snd Λ (E.X n) (E.X (n+1))
           let r := LinearMap.fst Λ (E.X (n+1)) (E.X (n+1+1))
           (p.comp (LinearMap.fst _ _ _)).prod
             (a • q.comp (LinearMap.fst _ _ _) + r.comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · change E.d n x.1.1 + b • (a • x.1.2 + x.2.1) =
        E.d n x.1.1 + (b*a) • x.1.2 + b • x.2.1
      rw [smul_add,mul_smul,add_assoc (E.d n x.1.1)]
    · change -E.d (n+1) (a • x.1.2 + x.2.1) =
        a • (-E.d (n+1) x.1.2 + x.2.2) + -(E.d (n+1) x.2.1 + a • x.2.2)
      rw [map_add,map_smul,smul_add,smul_neg]
      abel

def sectionMap : Chain (cone E b) (total E a b) where
  app _ := ((LinearMap.fst _ _ _).prod 0).prod ((LinearMap.snd _ _ _).prod 0)
  comm n x := by
    apply Prod.ext
    · apply Prod.ext
      · change E.d n x.1 + (b*a) • (0 : E.X (n+1)) + b • x.2 = E.d n x.1 + b • x.2
        rw [smul_zero,add_zero]
      · change -E.d (n+1) 0 + 0 = 0
        rw [map_zero,neg_zero,zero_add]
    · apply Prod.ext
      · change -(E.d (n+1) x.2 + a • (0 : E.X (n+1+1))) = -E.d (n+1) x.2
        rw [smul_zero,add_zero]
      · change - -E.d (n+1+1) 0 = 0
        rw [map_zero,neg_zero,neg_zero]

theorem retraction (n : ℤ) (x : (cone E b).X n) :
    (retract E a b).app n ((sectionMap E a b).app n x) = x := by
  apply Prod.ext
  · rfl
  · change a • (0 : E.X (n+1)) + x.2 = x.2
    rw [smul_zero,zero_add]

def H (n : ℤ) : (total E a b).X (n+1) →ₗ[Λ] (total E a b).X n :=
  LinearMap.prod 0 (LinearMap.prod 0
    ((LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _)))

theorem contract (n : ℤ) (x : (total E a b).X (n+1)) :
    (total E a b).d n (H E a b n x) + H E a b (n+1) ((total E a b).d (n+1) x) =
    x - (sectionMap E a b).app (n+1) ((retract E a b).app (n+1) x) := by
  apply Prod.ext
  · apply Prod.ext
    · change E.d n 0 + (b*a) • (0 : E.X (n+1)) + b • (0 : E.X (n+1)) + 0 = x.1.1 - x.1.1
      simp
    · change -E.d (n+1) 0 + x.1.2 + 0 = x.1.2 - 0
      simp
  · apply Prod.ext
    · change -(E.d (n+1) 0 + a • x.1.2) + 0 = x.2.1 - (a • x.1.2 + x.2.1)
      rw [map_zero]; abel
    · change - -E.d (n+1+1) x.1.2 + (-E.d (n+1+1) x.1.2 + x.2.2) = x.2.2 - 0
      abel

theorem retract_cover : Cover (retract E a b) where
  onto n x := ⟨_,retraction E a b n x⟩
  acyclic n x hx h0 := by
    refine ⟨H E a b n x,?_,?_⟩
    · have h := contract E a b n x
      rwa [hx,h0,map_zero,map_zero,add_zero,sub_zero] at h
    · apply Prod.ext
      · rfl
      · change a • (0 : E.X (n+1)) + 0 = 0
        rw [smul_zero,add_zero]

#print axioms retraction
#print axioms contract
#print axioms retract_cover
end
end HigherReconstruction.DiagonalTriangle
