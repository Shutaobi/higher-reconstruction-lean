import HigherReconstruction.PaperJoins.Sec085SeparateRawDisplaySameGenuineDGAndAllOriginalRoofs
import HigherReconstruction.PeifferPerfectPath

/-! Re-select the auxiliary *raw cochain* triangle flags of every perfect
source uniformly, before using the perfect-model choice. Keep each
actual base, every genuine H* triangle, degreewise chain table, marked
endomorphism dga, quotient W/q, completion Z/j/iota, and all universal
properties. This selection does not claim a new strict arrow from an
arbitrary fixed old display that was not chosen this way. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.HHPrimitive.COS
universe u v w
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 900000
variable {k : Type u} [Field k]
variable {O : Type v} {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
variable {A : DG k C}

/-- Only the domain of the already specified quotient arrow has a
new auxiliary display. Its genuine graded functor and all cochains
are identical, and the actual W→Z completion arrow is untouched. -/
def DG.Model.withInitialSourceRawFlags85 (a : DG.Model A) : DG.Model A.withRawVacantTriangles85 where
  cones := a.cones
  fill := a.fill
  V := a.V
  lin := a.lin
  W := a.W
  q := a.q
  quotient := ⟨a.quotient.arrow.fromRawVacantSource85,a.quotient.roofs,a.quotient.kill⟩
  fractions := a.fractions
  Z := a.Z
  j := a.j
  ι := a.ι
  closure := a.closure

theorem DG.Model.initialRawFlagsHaveExactSameDescent85 (a : DG.Model A)
    {U : Type w} {D : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k D] (L : DG k D) :
    DG.Descends A.withRawVacantTriangles85 a.W a.q C.Intrinsic L ↔
      DG.Descends A a.W a.q C.Intrinsic L := by
  constructor
  · intro h f F r kill
    exact h r.rawVacantSource85 kill
  · intro h f F r kill
    exact h r.restoreRawSource85 kill

theorem DG.Model.initialRawFlagsKeepUniversal85 (a : DG.Model A)
    {U : Type v} {D : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k D]
    {B : DG k D} (b : DG.Model B) :
    a.withInitialSourceRawFlags85.Universal b.withInitialSourceRawFlags85 ↔ a.Universal b := by
  exact and_congr (a.initialRawFlagsHaveExactSameDescent85 b.W) Iff.rfl

def Perfect.selectInitialSourceRawFlags85 (K : Perfect.{u,v} k) : Perfect.{u,v} k where
  perf D := (K.perf D).B.withRawVacantTriangles85.world
  model D := (K.model D).withInitialSourceRawFlags85
  extension e := by
    obtain ⟨f,F,t,ht⟩ := K.extension e
    exact ⟨f,F,t.bothRawVacant85,t.bothRawVacant85.quasi_iff.mpr (t.quasi_iff.mp ht)⟩
  universal B E := ((K.model B).initialRawFlagsKeepUniversal85 (K.model E)).mpr (K.universal B E)

/-- The same objects and dg end arrows feed the original regular, q
and iota readers. In particular, this does NOT require moving W or Z. -/
theorem Perfect.initialRawFlagsKeepActualOriginalChart85 (K : Perfect.{u,v} k) (D : AlgebraDG k) :
    (K.selectInitialSourceRawFlags85.perf D).G = (K.perf D).G ∧
    (K.selectInitialSourceRawFlags85.perf D).B.chain.table = (K.perf D).B.chain.table ∧
    (∀ Q, (K.selectInitialSourceRawFlags85.perf D).B.endDG Q = (K.perf D).B.endDG Q) ∧
    (K.selectInitialSourceRawFlags85.model D).q = (K.model D).q ∧
    (K.selectInitialSourceRawFlags85.model D).W = (K.model D).W ∧
    (K.selectInitialSourceRawFlags85.model D).Z = (K.model D).Z ∧
    (K.selectInitialSourceRawFlags85.model D).ι = (K.model D).ι :=
  ⟨rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩

#print axioms DG.Model.initialRawFlagsHaveExactSameDescent85
#print axioms DG.Model.initialRawFlagsKeepUniversal85
#print axioms Perfect.selectInitialSourceRawFlags85
#print axioms Perfect.initialRawFlagsKeepActualOriginalChart85
end HigherReconstruction.Periodic.Cat
end
