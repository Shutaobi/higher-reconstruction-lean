import HigherReconstruction.DiagonalInjectiveSupply

/-!
# Cokernel coordinates for a split embedding of underlying complexes

Use ker r as a concrete model of the cokernel of i, not as a dg
submodule. Only the projection to the cokernel will be right-linear.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Injection
variable (s : Injection M)

abbrev K (X : Q.Obj) (n : ℤ) := LinearMap.ker ((s.r X).app n)

def proj (X : Q.Obj) (n : ℤ) : (s.J.c X).X n →ₗ[Λ] s.K X n where
  toFun z := ⟨z - (s.i.atObj X).app n ((s.r X).app n z),
    by rw [LinearMap.mem_ker,map_sub,s.retract,sub_self]⟩
  map_add' z w := by
    apply Subtype.ext
    change z+w - (s.i.atObj X).app n ((s.r X).app n (z+w)) =
      (z - (s.i.atObj X).app n ((s.r X).app n z)) +
      (w - (s.i.atObj X).app n ((s.r X).app n w))
    rw [map_add,map_add]
    abel
  map_smul' a z := by
    apply Subtype.ext
    change a • z - (s.i.atObj X).app n ((s.r X).app n (a • z)) =
      a • (z - (s.i.atObj X).app n ((s.r X).app n z))
    rw [map_smul,map_smul,smul_sub]

theorem proj_eq (X : Q.Obj) (n : ℤ) (z : (s.J.c X).X n) :
    (s.proj X n z).val = z - (s.i.atObj X).app n ((s.r X).app n z) := rfl

theorem proj_val (X : Q.Obj) (n : ℤ) (z : s.K X n) :
    s.proj X n z.val = z := by
  apply Subtype.ext
  rw [proj_eq,show (s.r X).app n z.val = 0 from z.property,map_zero,sub_zero]

theorem proj_i (X : Q.Obj) (n : ℤ) (x : (M.c X).X n) :
    s.proj X n ((s.i.atObj X).app n x) = 0 := by
  apply Subtype.ext
  rw [proj_eq,s.retract,sub_self]
  rfl

def d (X : Q.Obj) (n : ℤ) : s.K X n →ₗ[Λ] s.K X (n+1) :=
  (((s.J.c X).d n).comp (s.K X n).subtype).codRestrict (s.K X (n+1)) (fun z => by
    change (s.r X).app (n+1) ((s.J.c X).d n z.val) = 0
    rw [← (s.r X).comm,show (s.r X).app n z.val = 0 from z.property,map_zero])

theorem d_proj (X : Q.Obj) (n : ℤ) (z : (s.J.c X).X n) :
    s.d X n (s.proj X n z) = s.proj X (n+1) ((s.J.c X).d n z) := by
  apply Subtype.ext
  change (s.J.c X).d n (s.proj X n z).val = _
  rw [proj_eq,map_sub,(s.i.atObj X).comm,(s.r X).comm,proj_eq]

def cokerC (X : Q.Obj) : Cochain.{u,v} Λ where
  X n := s.K X n
  d := s.d X
  dd n z := Subtype.ext ((s.J.c X).dd n z.val)

#print axioms proj_val
#print axioms d_proj
end Injection
end
end HigherReconstruction.DiagonalEnriched
