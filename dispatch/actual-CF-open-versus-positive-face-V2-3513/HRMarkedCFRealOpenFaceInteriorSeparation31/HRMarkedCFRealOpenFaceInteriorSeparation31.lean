import HigherReconstruction.HRMarkedCFRealOpenFaceZeroLabels31
import HigherReconstruction.HRMarkedCFRealGroundCollarCoordinates31

/-! An open original real collision cannot be an interior collapse
at positive height. This uses a genuine vanished original aerial
coordinate, or the two actual consecutive ground labels in the
ground-only case. It is not a statement about deeper corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1500000

def CFInteriorOpenSignature31 (p : Vertex b m → K × K) : Prop :=
  (∀ i : Fin (b+1), 0 < (p (.inl i)).2) ∧
    StrictMono (fun j : Fin m => (p (.inr j)).1)

theorem cfRealOpenFace_zero_degeneracy31 :
    (∃ i : Fin (b+1), (cfRealNearParentPoint31 F h x y 0 (.inl i)).2 = 0) ∨
    ∃ i j : Fin m, i < j ∧
      (cfRealNearParentPoint31 F h x y 0 (.inr i)).1 =
      (cfRealNearParentPoint31 F h x y 0 (.inr j)).1 := by
  by_cases ha : F.aerials.Nonempty
  · obtain ⟨i,hi⟩ := ha
    exact Or.inl ⟨i,(cfRealOpenFaceZeroAir_label31 F h x y i).mpr hi⟩
  · have h₀ : F.aerials.card=0 := by
      by_contra he
      exact ha (Finset.card_pos.mp (Nat.pos_of_ne_zero he))
    let i := cfRealGroundCollarLabel31 F h h₀ 0
    let j := cfRealGroundCollarLabel31 F h h₀ 1
    have lo : i.val=F.before+0 := cfRealGroundCollarLabel_rank31 F h h₀ 0
    have hi : j.val=F.before+1 := cfRealGroundCollarLabel_rank31 F h h₀ 1
    have hij : i < j := by
      change i.val < j.val
      omega
    have ei := (cfRealOpenFaceZeroGround_center31 F h x y i).mpr
      (cfRealGroundCollarLabel_mem31 F h h₀ 0)
    have ej := (cfRealOpenFaceZeroGround_center31 F h x y j).mpr
      (cfRealGroundCollarLabel_mem31 F h h₀ 1)
    exact Or.inr ⟨i,j,hij,ei.trans ej.symm⟩

/-- Even an arbitrary real affine gauge preserves the original zero
height or the original duplicated ground label. In particular the
positive affine gauges of the compactification cannot identify them. -/
theorem cfRealOpenFace_notAffineInterior31 (p : Vertex b m → K × K)
    (hp : CFInteriorOpenSignature31 p) (a s : K)
    (e : ∀ v, p v = cfAffinePoint31 a s (cfRealNearParentPoint31 F h x y 0 v)) : False := by
  rcases cfRealOpenFace_zero_degeneracy31 F h x y with ⟨i,hi⟩ | ⟨i,j,hij,he⟩
  · have ei := congrArg (fun q : K × K => q.2) (e (.inl i))
    change (p (.inl i)).2 = s * (cfRealNearParentPoint31 F h x y 0 (.inl i)).2 at ei
    rw [hi,mul_zero] at ei
    exact (ne_of_gt (hp.1 i)) ei
  · have ep (k : Fin m) : (p (.inr k)).1 =
        a + s*(cfRealNearParentPoint31 F h x y 0 (.inr k)).1 :=
      congrArg (fun q : K × K => q.1) (e (.inr k))
    apply (ne_of_lt (hp.2 hij))
    exact (ep i).trans ((congrArg (fun q : K => a + s*q) he).trans (ep j).symm)

#print axioms cfRealOpenFace_zero_degeneracy31
#print axioms cfRealOpenFace_notAffineInterior31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
