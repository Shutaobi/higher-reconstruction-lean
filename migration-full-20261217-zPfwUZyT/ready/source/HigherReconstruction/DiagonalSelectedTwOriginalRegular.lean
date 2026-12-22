import HigherReconstruction.DiagonalSelectedTwThroughFree
import HigherReconstruction.DiagonalSelectedTwMixed
/-! Obtain a pointed roof from the actual strict endomorphism zigzag.
The free models, right adjoints and comparison zigzag are no longer
hypotheses. The proof does not assert that the input zigzag is equal
to the one constructed using the common homotopy squares. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Replacement
open PointRecovery PointRecovery.Morita HHPrimitive HHBarMap
open BRTV DGRight
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 9200
variable {k : Type} [Field k] {C : Category.{0,0,1} k}

def include_one (C : Category.{0,0,1} k) (x : C.Obj) :
    (Table.single (C.dg.atLabel x)).Embedding C.dg :=
  ⟨fun _ => x,Table.identity (Table.single (C.dg.atLabel x))⟩

theorem regular (x : C.Obj) (gen : ∀ z, C.dg.Hull x z)
    (ok : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg) :
    ∃ p : Route C (perfect (indexed (Assemble.dg (C.dg.atLabel x)))),
      p.carries x (free (indexed (Assemble.dg (C.dg.atLabel x)))) := by
  obtain ⟨p,hp⟩ := at_algebra _ (C:=C) (include_one C x) gen ok
  obtain ⟨q,hq⟩ := step (DGRight.restore (C.dg.atLabel x))
  exact ⟨p.trans q,free (C.dg.atLabel x),hp,hq⟩

variable {R : Type} [CommRing R] [Algebra k R] [IsLocalRing R]
    {S : Singularity k R} {M : Category.{0,0,1} k}

theorem pointed (hs : S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg)
    (hm : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg) (e : M.Obj)
    (p : COS.Zigzag (Assemble.dg (S.supported.dg.atLabel S.marked))
      (Assemble.dg (M.dg.atLabel e))) : Nonempty (Singularity.PointedRoof S M e) := by
  let B := M.hull e
  let y : B.Obj := ⟨e,.base⟩
  have ok : B.dg.Pretriangulated ∧ Table.Karoubi.closed B.dg :=
    ⟨Table.Hull.pre (L:=M.dg) e hm,Table.Hull.closed idc e⟩
  obtain ⟨l,hl⟩ := regular (C:=S.supported) S.marked S.generates hs
  obtain ⟨r,hr⟩ := regular (C:=B) y (Table.Hull.generator (L:=M.dg) e) ok
  obtain ⟨a,ha⟩ := DGRight.along p
  let q : Route B S.supported := r.trans (a.symm.trans l.symm)
  have eq : q.carries y S.marked :=
    ⟨free (indexed (Assemble.dg (M.dg.atLabel e))),hr,
      free (indexed (Assemble.dg (S.supported.dg.atLabel S.marked))),ha,hl⟩
  exact ⟨B,y,q,⟨id,Table.identity B.dg⟩,eq,⟨Table.Match.refl _ _⟩⟩

theorem each (S : Singularity k R) (M : Category.{0,0,1} k) : KellerAt S M :=
  fun hs hm idc e p _ => pointed hs hm idc e p

#print axioms include_one
#print axioms regular
#print axioms pointed
#print axioms each
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Replacement
end
