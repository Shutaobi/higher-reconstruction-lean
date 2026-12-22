import HigherReconstruction.HRMarkedCFOriginalS1OutsideLabels31
import HigherReconstruction.HRMarkedCFInteriorNormalSpecialization31
import HigherReconstruction.HRMarkedCFRealActualFactorCoordinates31

/-! Every literal original S1 arc, not merely one chart with a
pre-selected number of inside edges. An exterior arc reads the same
contracted parent pairs at the zero-scale tangent, while any original
inside arc has its regularized value on the genuine same planar pair. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1)))
set_option maxHeartbeats 1520000

abbrev CFOriginalS1PointJet31 (K : Type z) := (K × K) × (K × K)

def cfOriginalS1InsertPair31 (s ds : K) (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) :
    Vertex b m → CFOriginalS1PointJet31 K
  | .inl i => if h : i ∈ A then
      let c := Q (cfOriginalS1AerialMark31 A m)
      let p := P ⟨i,h⟩
      (c.1 + s • p.1,cfInteriorNormalVelocity31 c.2 p.1 p.2 s ds)
    else Q (cfOriginalS1DecodeOuter31 A (.inl i))
  | .inr j => Q (.inr j)

theorem cfOriginalS1InsertPair_inner31 (s ds : K) (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (i : Fin (b+1)) (hi : i ∈ A) :
    let c := Q (cfOriginalS1AerialMark31 A m)
    let p := P ⟨i,hi⟩
    cfOriginalS1InsertPair31 A s ds P Q (.inl i) =
      (c.1+s • p.1,cfInteriorNormalVelocity31 c.2 p.1 p.2 s ds) := by
  simp only [cfOriginalS1InsertPair31,dif_pos hi]

theorem cfOriginalS1InsertPair_face31 (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (v : Vertex b m) :
    cfOriginalS1InsertPair31 A 0 0 P Q v = Q (cfOriginalS1DecodeOuter31 A v) := by
  cases v with
  | inl i =>
    by_cases hi : i ∈ A
    · simp [cfOriginalS1InsertPair31,cfOriginalS1DecodeOuter31,hi,cfInteriorNormalVelocity31]
    · simp [cfOriginalS1InsertPair31,hi]
  | inr j => rfl

def cfOriginalS1RawEdge31 (s ds : K) (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (e : Arc b m) : K :=
  let p := cfOriginalS1InsertPair31 A s ds P Q (.inl e.1)
  let q := cfOriginalS1InsertPair31 A s ds P Q e.2
  cfRealAmbientProp31 p.1 q.1 p.2 q.2

def cfOriginalS1InnerRegularized31 (s ds : K) (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (i j : ↥A) : K :=
  let c := Q (cfOriginalS1AerialMark31 A m)
  let p := P i
  let q := P j
  dArg (q.1-p.1) (q.2-p.2) - cfInteriorNormalReflected31 c.1 c.2 p.1 q.1 p.2 q.2 s ds

theorem cfOriginalS1RawEdge_inner31 (s ds : K) (hs : s ≠ 0) (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (i j : ↥A) :
    cfOriginalS1RawEdge31 A s ds P Q (i.val,.inl j.val) =
      cfOriginalS1InnerRegularized31 A s ds P Q i j := by
  simp only [cfOriginalS1RawEdge31,cfOriginalS1InsertPair_inner31 A s ds P Q i.val i.property,
    cfOriginalS1InsertPair_inner31 A s ds P Q j.val j.property,cfRealAmbientProp31,
    cfOriginalS1InnerRegularized31]
  change cfInteriorNormalDirect31 _ _ _ _ _ _ s ds -
      cfInteriorNormalReflected31 _ _ _ _ _ _ s ds = _
  rw [cfInteriorNormalDirect_exact31 _ _ _ _ _ _ s ds hs]

theorem cfOriginalS1InnerRegularized_face31 (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (i j : ↥A) :
    cfOriginalS1InnerRegularized31 A 0 0 P Q i j =
      dArg ((P j).1-(P i).1) ((P j).2-(P i).2) := by
  simp only [cfOriginalS1InnerRegularized31,cfInteriorNormalReflected_face31,sub_zero]

theorem cfOriginalS1RawEdge_outer_face31 (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (e : Arc b m) :
    let p := Q (cfOriginalS1DecodeOuter31 A (.inl e.1))
    let q := Q (cfOriginalS1DecodeOuter31 A e.2)
    cfOriginalS1RawEdge31 A 0 0 P Q e = cfRealAmbientProp31 p.1 q.1 p.2 q.2 := by
  simp only [cfOriginalS1RawEdge31,cfOriginalS1InsertPair_face31]

#print axioms cfOriginalS1InsertPair_face31
#print axioms cfOriginalS1RawEdge_inner31
#print axioms cfOriginalS1InnerRegularized_face31
#print axioms cfOriginalS1RawEdge_outer_face31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
