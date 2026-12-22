import HigherReconstruction.DiagonalOrthogonalUp

/-! # A signed desuspension exists for every unbounded right module -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

namespace Lower
variable (P : ModuleR Q)

def castAt (C : Cochain.{u,v} Λ) {m n : ℤ} (e : m=n) : C.X m ≃ₗ[Λ] C.X n :=
  e ▸ LinearEquiv.refl _ _

abbrev X (U : Q.Obj) (n : ℤ) := (P.c U).X (n-1)
def place (U : Q.Obj) (n : ℤ) : (P.c U).X n ≃ₗ[Λ] X P U (n+1) :=
  castAt (P.c U) (by omega)

def d (U : Q.Obj) (n : ℤ) : X P U n →ₗ[Λ] X P U (n+1) :=
  -atD (P.c U) (n-1) (n+1-1) (by omega)

theorem d_cast (C : Cochain.{u,v} Λ) {a b : ℤ} (ha : n=a) (hb : n+1=b)
    (e : a+1=b) (x : C.X n) :
    atD C a b e (castAt C ha x) = castAt C hb (C.d n x) := by
  subst b
  subst a
  rfl

theorem d_place (U : Q.Obj) (n : ℤ) (x : (P.c U).X n) :
    d P U (n+1) (place P U n x) = -place P U (n+1) ((P.c U).d n x) :=
  congrArg Neg.neg (d_cast (P.c U) (n:=n) (a:=n+1-1) (b:=n+1+1-1)
    (by omega) (by omega) (by omega) x)

def complex (U : Q.Obj) : Cochain.{u,v} Λ where
  X := X P U
  d := d P U
  dd n x := by
    obtain ⟨a,rfl⟩ : ∃ a : ℤ,n=a+1 := ⟨n-1,by omega⟩
    obtain ⟨y,rfl⟩ := (place P U a).surjective x
    rw [d_place,map_neg,d_place,(P.c U).dd,map_zero,neg_zero,neg_zero]

variable {U V : Q.Obj}
def act (n q t : ℤ) (e : n+q=t) :
    (Q.arrows U V).X q →ₗ[Λ] X P V n →ₗ[Λ] X P U t :=
  P.act (n-1) q (t-1) (by omega)

theorem act_cast {a b : ℤ} (ha : n=a) (hb : t=b) (e : n+q=t) (g : (Q.arrows U V).X q)
    (x : (P.c V).X n) :
    P.act a q b (by omega) g (castAt (P.c V) ha x) =
      castAt (P.c U) hb (P.act n q t e g x) := by
  subst a
  subst b
  rfl

theorem act_place (e : n+q=t) (g : (Q.arrows U V).X q) (x : (P.c V).X n) :
    act P (n+1) q (t+1) (shifted e) g (place P V n x) =
      place P U t (P.act n q t e g x) :=
  act_cast P (a:=n+1-1) (b:=t+1-1) (by omega) (by omega) e g x

theorem leibniz (e : n+q=t) (g : (Q.arrows U V).X q) (x : X P V n) :
    d P U t (act P n q t e g x) =
      act P (n+1) q (t+1) (shifted e) g (d P V n x) +
      twist n (act P n (q+1) (t+1) (by omega) ((Q.arrows U V).d q g) x) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℤ,n=a+1 := ⟨n-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℤ,t=b+1 := ⟨t-1,by omega⟩
  obtain ⟨y,rfl⟩ := (place P V a).surjective x
  rw [act_place P (show a+q=b by omega),d_place,d_place,map_neg,act_place P (show a+1+q=b+1 by omega),
    act_place P (show a+(q+1)=b+1 by omega),act_d,map_add,twist_map,twist_succ,neg_add]

def module : ModuleR Q where
  c := complex P
  act := act P
  unital U n x := P.unital U (n-1) x
  assoc n q r x g f := act_assoc P (n:=n-1) (q:=q) (r:=r) (m:=n+q-1) (t:=n+q+r-1)
    (by omega) (by omega) (by omega) x g f
  leibniz _ _ x g := leibniz P rfl g x

def iso : Up P (module P) where
  app := place P
  comm := d_place P
  natural _ _ _ := (act_place P _ _ _).symm

#print axioms module
#print axioms iso
end Lower
end
end HigherReconstruction.DiagonalEnriched
