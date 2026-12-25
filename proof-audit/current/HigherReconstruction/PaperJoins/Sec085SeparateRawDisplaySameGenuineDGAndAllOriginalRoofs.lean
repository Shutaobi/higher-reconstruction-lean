import HigherReconstruction.DiagonalPeriodTable
import HigherReconstruction.HHPeriodEnd
import HigherReconstruction.HHPeriodDGCompose

/-! A transparent display change on *raw* total cochains only. It is
not implemented as a change to an existing source, a source q, or any
triangle of the original cohomological category C. The new source is
separate, and the comparison of arbitrary roofs is proved both ways.
No hypothesis about images of actual distinguished H* triangles is
removed. In particular, no strict inverse from an arbitrary old raw
display to its raw-vacant counterpart is asserted. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v w
set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 850000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
variable {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
variable [Enriched k C] [Enriched k D] {f : O → U} {F : Functor C D f}

def rawVacantTriangleCat85 (T : HigherReconstruction.Periodic.Cat.{u} O) :
    HigherReconstruction.Periodic.Cat.{u} O :=
  { T with Dist := fun _ _ _ => False }

instance rawVacantTriangleEnriched85 (T : HigherReconstruction.Periodic.Cat.{u} O)
    [Enriched k T] : Enriched k (rawVacantTriangleCat85 T) where
  scalar X Y := (inferInstance : Module k (T.Hom X Y))
  weight {X Y i} r {a} h := Enriched.weight (C:=T) (X:=X) (Y:=Y) (i:=i) (a:=a) r h
  smul_left {X Y Z} r a b := Enriched.smul_left (C:=T) (X:=X) (Y:=Y) (Z:=Z) r a b
  smul_right {X Y Z} r a b := Enriched.smul_right (C:=T) (X:=X) (Y:=Y) (Z:=Z) r a b

def Chains.withRawVacantTriangles85 (T : Chains k O) : Chains k O where
  raw := rawVacantTriangleCat85 T.raw
  d := T.d
  internal := T.internal
  zero := T.zero
  shift := T.shift
  unit := T.unit
  leibniz := T.leibniz

def DG.withRawVacantTriangles85 (A : DG k C) : DG k C where
  chain := A.chain.withRawVacantTriangles85
  cohom := A.cohom
  one := A.one
  mul := A.mul

theorem actualRawVacantDisplayLeavesAllGeometricAndChainData85 (A : DG k C) :
    A.withRawVacantTriangles85.world.G = A.world.G ∧
    A.withRawVacantTriangles85.chain.table = A.chain.table ∧
    ∀ X, A.withRawVacantTriangles85.endDG X = A.endDG X :=
  ⟨rfl,rfl,fun _ => rfl⟩

variable {A : DG k C} {B : DG k D}

/-- Keep the graded exact functor F, its original true triangle action,
the full raw map and every cohomology square. Only the domain's extra
test on raw cochain arrows has no witnesses. -/
def DG.Strict.fromRawVacantSource85 (s : Strict A B F) :
    Strict A.withRawVacantTriangles85 B F where
  actual := {
    raw := {
      map := s.actual.raw.map
      grade := s.actual.raw.grade
      one := s.actual.raw.one
      mul := s.actual.raw.mul
      tri h := False.elim h.dist }
    linear := s.actual.linear
    chain := s.actual.chain }
  square := s.square

def DG.Strict.bothRawVacant85 (s : Strict A B F) :
    Strict A.withRawVacantTriangles85 B.withRawVacantTriangles85 F where
  actual := {
    raw := {
      map := s.actual.raw.map
      grade := s.actual.raw.grade
      one := s.actual.raw.one
      mul := s.actual.raw.mul
      tri h := False.elim h.dist }
    linear := s.actual.linear
    chain := s.actual.chain }
  square := s.square

/-- A map already landing in the raw-vacant target cannot take a raw
source triangle to a witness in False. It therefore also lands in the
original display, with *identical* underlying chain and H* maps. The
converse without changing its source is deliberately not postulated. -/
def DG.Strict.restoreRawTarget85 (s : Strict A B.withRawVacantTriangles85 F) :
    Strict A B F where
  actual := {
    raw := {
      map := s.actual.raw.map
      grade := s.actual.raw.grade
      one := s.actual.raw.one
      mul := s.actual.raw.mul
      tri h := False.elim (s.actual.raw.tri h).dist }
    linear := s.actual.linear
    chain := s.actual.chain }
  square := s.square

/-- This is a strict *quasi*-identity from the new display to the old
one on the original exact H* category (no inverse strict map claimed). -/
theorem actualRawDisplayQuasiIdent85 (A : DG k C) :
    ((DG.Strict.ident A).fromRawVacantSource85).Quasi :=
  ((DG.Strict.ident A).fromRawVacantSource85).quasi_iff.mpr C.ident_equivalence

/-- Put the new display on the freely chosen roof middle as well.
This changes neither endpoint H* functor nor the comparison square. -/
def DG.Roof.rawVacantSource85 (r : Roof A B F) : Roof A.withRawVacantTriangles85 B F where
  M := r.M
  S := r.S
  middle := r.middle.withRawVacantTriangles85
  leftObj := r.leftObj
  rightObj := r.rightObj
  left := r.left
  right := r.right
  p := r.p.bothRawVacant85
  t := r.t.fromRawVacantSource85
  left_qi := r.p.bothRawVacant85.quasi_iff.mpr r.left_equiv
  agree := r.agree

def DG.Roof.restoreRawSource85 (r : Roof A.withRawVacantTriangles85 B F) : Roof A B F where
  M := r.M
  S := r.S
  middle := r.middle
  leftObj := r.leftObj
  rightObj := r.rightObj
  left := r.left
  right := r.right
  p := r.p.restoreRawTarget85
  t := r.t
  left_qi := r.p.restoreRawTarget85.quasi_iff.mpr r.left_equiv
  agree := r.agree

theorem actualAllOriginalRoofsUnaffectedByRawSourceDisplay85 :
    Nonempty (DG.Roof A.withRawVacantTriangles85 B F) ↔ Nonempty (DG.Roof A B F) :=
  ⟨fun ⟨r⟩ => ⟨r.restoreRawSource85⟩,fun ⟨r⟩ => ⟨r.rawVacantSource85⟩⟩

#print axioms actualRawVacantDisplayLeavesAllGeometricAndChainData85
#print axioms actualRawDisplayQuasiIdent85
#print axioms actualAllOriginalRoofsUnaffectedByRawSourceDisplay85
end HigherReconstruction.Periodic.Cat
end
