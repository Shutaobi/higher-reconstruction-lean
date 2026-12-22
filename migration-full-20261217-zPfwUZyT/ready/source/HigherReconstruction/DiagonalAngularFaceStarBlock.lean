import HigherReconstruction.DiagonalAngularFaceStarCluster
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace StarCluster.Index
variable {m b s l : ℕ} (C : Index m s l)

def pick (hs : 0 < s) (i : Fin (l+1)) : Fin m :=
  C.split.symm (Sum.elim (fun _ => .inl ⟨0,hs⟩) Sum.inr (C.quotient.symm i))

theorem collapse_pick (hs : 0 < s) (i : Fin (l+1)) : C.collapse (C.pick hs i) = i := by
  unfold collapse pick
  rw [Equiv.apply_symm_apply]
  have h := C.quotient.apply_symm_apply i
  cases z : C.quotient.symm i with
  | inl j =>
    have q : j = 0 := Subsingleton.elim _ _
    simpa [mark,z,q] using h
  | inr j => simpa [z] using h

def lift (hs : 0 < s) (v : Vertex b (l+1)) : Vertex (b+1) m :=
  Sum.elim (fun i => .inl (embed i)) (fun j => .inr (C.pick hs j)) v

theorem lift_face (hs : 0 < s) (i : Fin (b+1)) (v : Vertex b (l+1))
    (y dy : Fin s → K) (x u : Chart K b (l+1)) :
    form (C.chart 0 y x) (C.tangentChart 0 dy u) (embed i) (C.lift hs v) = form x u i v := by
  cases v with
  | inl j => exact C.outer_aerial i j 0 y dy x u
  | inr j =>
    simpa only [C.collapse_pick] using C.outer_ground_face i (C.pick hs j) y dy x u

def axes (t : Slot 0 s ⊕ Slot b (l+1)) : (Fin s → K) × Chart K b (l+1) :=
  Sum.elim (fun i => (Pi.single (down s i) 1,0)) (fun i => (0,Pi.single i 1)) t

def circleFree (y : Fin s → K) : Chart K 0 s := y ∘ down s

def selected (hs : 0 < s) (G : Graph b (l+1)) (e : K) (y : Fin s → K)
    (x : Chart K b (l+1)) : Matrix (Slot 0 s ⊕ Slot b (l+1)) (Slot 0 s ⊕ Slot b (l+1)) K :=
  Matrix.of fun r t =>
    let v := axes (K:=K) t
    match r with
    | .inl i => form (C.chart e y x) (C.tangentChart e v.1 v.2)
        moving (.inr (C.split.symm (.inl (down s i))))
    | .inr i => form (C.chart e y x) (C.tangentChart e v.1 v.2)
        (embed (G.src i)) (C.lift hs (G.dst i))

def regular (hs : 0 < s) (G : Graph b (l+1)) (e : K) (y : Fin s → K)
    (x : Chart K b (l+1)) : Matrix (Slot 0 s ⊕ Slot b (l+1)) (Slot 0 s ⊕ Slot b (l+1)) K :=
  Matrix.of fun r t =>
    let v := axes (K:=K) t
    match r with
    | .inl i => RealCluster.ground (y (down s i)) (v.1 (down s i))
    | .inr i => form (C.chart e y x) (C.tangentChart e v.1 v.2)
        (embed (G.src i)) (C.lift hs (G.dst i))

theorem selected_away (hs : 0 < s) (G : Graph b (l+1)) {e : K} (he : e ≠ 0) (y : Fin s → K)
    (x : Chart K b (l+1)) :
    C.selected hs G e y x = C.regular hs G e y x := by
  ext i j
  cases i with
  | inl i => exact C.inner_ground (down s i) he y _ x _
  | inr i => rfl

theorem zero_form (x : Chart K b (l+1)) (i : Fin (b+1)) (v : Vertex b (l+1)) :
    form x 0 i v = 0 := by
  have a (i : Fin (b+1)) : speed (0 : Chart K b (l+1)) i = 0 := by
    cases i using Fin.cases <;> rfl
  have t : tangent (0 : Chart K b (l+1)) v = 0 := by
    cases v with
    | inl j => exact a j
    | inr j => rfl
  simp [form,a,t,dArg,bar]

theorem star_row (y : Fin s → K) (i j : Slot 0 s) :
    (graph s).rows (circleFree (K:=K) y) i j =
      RealCluster.ground (y (down s i)) ((Pi.single (down s j) (1:K) : Fin s → K) (down s i)) := by
  rw [matrix,RealCluster.ground_eval]
  by_cases h : i = j
  · subst j
    simp [circleFree]
  · have q : down s i ≠ down s j := fun z => h ((down s).injective z)
    simp [Matrix.diagonal_apply_ne _ h,Pi.single_eq_of_ne q]

theorem exact_block (hs : 0 < s) (G : Graph b (l+1)) (y : Fin s → K) (x : Chart K b (l+1)) :
    C.regular hs G 0 y x =
      Matrix.fromBlocks ((graph s).rows (circleFree (K:=K) y)) 0 0 (G.rows x) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact (star_row y i j).symm
  · change RealCluster.ground (y (down s i)) 0 = 0
    simp [RealCluster.ground_eval]
  · change form (C.chart 0 y x) (C.tangentChart 0 (Pi.single (down s j) 1) 0)
      (embed (G.src i)) (C.lift hs (G.dst i)) = 0
    rw [C.lift_face,zero_form]
  · exact C.lift_face hs (G.src i) (G.dst i) y 0 x (Pi.single j 1)

theorem exact_det (hs : 0 < s) (G : Graph b (l+1)) (y : Fin s → K) (x : Chart K b (l+1)) :
    (C.regular hs G 0 y x).det = ((graph s).rows (circleFree (K:=K) y)).det * (G.rows x).det := by
  rw [C.exact_block,Matrix.det_fromBlocks_zero₁₂]

#print axioms collapse_pick
#print axioms lift_face
#print axioms selected_away
#print axioms exact_block
#print axioms exact_det
end StarCluster.Index

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

