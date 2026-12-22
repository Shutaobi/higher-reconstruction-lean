import HigherReconstruction.DiagonalEnhancementAction
import HigherReconstruction.DiagonalRightCone

/-! Literal dg Yoneda singletons on the actual object universe.
The constructions use the original Table hom, differential and compositions,
with no replacement label type or smallness hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

def singletonRightSource31 : Source.{u,v,w} k where
  Obj := S
  arrows := L.hom
  unit := L.id
  mul _ _ f g := L.m rfl f g

def singletonRightRep31 (A : S) : ModuleR (singletonRightSource31 L) where
  c T := L.hom T A
  act {X Y} _ _ _ e := (L.m (a:=X) (b:=Y) (c:=A) e).flip
  unital _ _ x := (L.unit x).2
  assoc _ _ _ x g f := L.assoc rfl rfl x g f
  leibniz _ _ x f := L.leibniz rfl x f

variable {L} {A B : S}

def singletonRightPost31 (f : L.ZMap A B 0) :
    Natural (singletonRightRep31 L A) (singletonRightRep31 L B) where
  atObj T := L.post T f
  natural {U V} n q t e j x := by
    change L.m (zero_add t) f.val (L.m e x j) =
      L.m e (L.m (zero_add n) f.val x) j
    exact (L.reassoc (zero_add n) e e (zero_add t) f.val x j).symm

/-- Read a closed right transformation at the actual primitive unit. -/
def singletonRightRead31
    (η : Natural (singletonRightRep31 L A) (singletonRightRep31 L B)) :
    L.ZMap A B 0 :=
  ⟨(η.atObj A).app 0 (L.id A),by
    change (L.hom A B).d 0 ((η.atObj A).app 0 (L.id A)) = 0
    have h := (η.atObj A).comm 0 (L.id A)
    change (L.hom A B).d 0 ((η.atObj A).app 0 (L.id A)) =
      (η.atObj A).app 1 ((L.hom A A).d 0 (L.id A)) at h
    exact h.trans ((congrArg ((η.atObj A).app 1) (L.closed A)).trans (map_zero _))⟩

theorem singletonRightRead_post31 (f : L.ZMap A B 0) :
    singletonRightRead31 (singletonRightPost31 f) = f := by
  apply Subtype.ext
  exact (L.unit f.val).2

theorem singletonRightPost_read_at31
    (η : Natural (singletonRightRep31 L A) (singletonRightRep31 L B))
    (T : S) (n : ℤ) (x : (L.hom T A).X n) :
    ((singletonRightPost31 (singletonRightRead31 η)).atObj T).app n x =
      (η.atObj T).app n x := by
  have h := η.natural (X:=T) (Y:=A) 0 n n (zero_add n) x (L.id A)
  change (η.atObj T).app n (L.m (zero_add n) (L.id A) x) =
    L.m (zero_add n) ((η.atObj A).app 0 (L.id A)) x at h
  rw [(L.unit x).1] at h
  exact h.symm

#print axioms singletonRightSource31
#print axioms singletonRightRep31
#print axioms singletonRightPost31
#print axioms singletonRightRead31
#print axioms singletonRightRead_post31
#print axioms singletonRightPost_read_at31
end HigherReconstruction.PointRecovery.Morita.Table
end
