import HigherReconstruction.DiagonalBRTVTableHomLiftDownQuasiEquivalence31
import HigherReconstruction.DiagonalBRTVActualQuartetStrictMatchPullback31

/-! Lift only the labels of the finite-index table to the old
object universe. This does not raise its small Hom modules. It
allows transport of the four direct, literally Hom-raised arrows
through the already verified directed lowering. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower
universe u
variable {k : Type u} [Field k] {S T : Type u}

abbrev fixedQuartetObjUniverse31 (L : Table.{u,u,u} k S) : Morita.Category.{u,u,u+1} k :=
  ⟨ULift.{u+1} S,L.full (fun A : ULift.{u+1} S => A.down)⟩

def fixedObjRaisedOuterStrict31 {L : Table.{u,u,u} k S} {C : Morita.Category.{u,u,u+1} k} {φ : S → C.Obj}
    (f : Table.StrictConeFunctor31 (liftTable L) (liftTable C.dg) φ) :
    Table.StrictConeFunctor31 (liftHomCategory31 (fixedQuartetObjUniverse31 L)).dg
      (liftHomCategory31 C).dg (fun A => φ A.down) where
  map A B := f.map A.down B.down
  unit A := f.unit A.down
  comp e x y := f.comp e x y

def fixedObjRaisedInnerStrict31 {L : Table.{u,u,u} k S} {M : Table.{u,u,u} k T} {φ : S → T}
    (f : Table.StrictConeFunctor31 (liftTable L) (liftTable M) φ) :
    Table.StrictConeFunctor31 (liftHomCategory31 (fixedQuartetObjUniverse31 L)).dg
      (liftHomCategory31 (fixedQuartetObjUniverse31 M)).dg (fun A => ULift.up (φ A.down)) where
  map A B := f.map A.down B.down
  unit A := f.unit A.down
  comp e x y := f.comp e x y

def fixedObjRaisedOuterQE31 {L : Table.{u,u,u} k S} {C : Morita.Category.{u,u,u+1} k} {φ : S → C.Obj}
    (f : Table.StrictConeFunctor31 (liftTable L) (liftTable C.dg) φ)
    (hq : ∀ A B, Quasi (f.map A B))
    (hd : ∀ B, ∃ A, Nonempty ((liftTable C.dg).Match (φ A) B)) :
    Morita.QuasiEquivalence (liftHomCategory31 (fixedQuartetObjUniverse31 L)) (liftHomCategory31 C) :=
  strictActualQuasiEquiv31 (fixedObjRaisedOuterStrict31 f) (fun A B => hq A.down B.down) (by
    intro B
    obtain ⟨A,hA⟩ := hd B
    exact ⟨ULift.up A,hA⟩)

def fixedObjRaisedInnerQE31 {L : Table.{u,u,u} k S} {M : Table.{u,u,u} k T} {φ : S → T}
    (f : Table.StrictConeFunctor31 (liftTable L) (liftTable M) φ)
    (hq : ∀ A B, Quasi (f.map A B))
    (hd : ∀ B, ∃ A, Nonempty ((liftTable M).Match (φ A) B)) :
    Morita.QuasiEquivalence (liftHomCategory31 (fixedQuartetObjUniverse31 L))
      (liftHomCategory31 (fixedQuartetObjUniverse31 M)) :=
  strictActualQuasiEquiv31 (fixedObjRaisedInnerStrict31 f) (fun A B => hq A.down B.down) (by
    intro B
    obtain ⟨A,⟨m⟩⟩ := hd B.down
    exact ⟨ULift.up A,⟨⟨m.f,m.g,m.gf,m.fg⟩⟩⟩)

#print axioms fixedQuartetObjUniverse31
#print axioms fixedObjRaisedOuterQE31
#print axioms fixedObjRaisedInnerQE31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
