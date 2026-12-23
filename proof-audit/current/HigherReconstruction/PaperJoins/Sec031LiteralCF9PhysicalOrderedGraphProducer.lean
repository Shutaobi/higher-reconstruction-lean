import HigherReconstruction.PaperJoins.Sec031CFOriginalMatrixMomentRead
import HigherReconstruction.HHAngularCFMatrixFormula

/-! Formula (9) on the existing ordered tensor of LPs. No Seven, no Stokes,
no chart added, and no hypothesis identifying two linear operators. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic HigherReconstruction.BarTriangular
open HigherReconstruction.BarCoderivation PolyComparison.Flow PolyComparison
open Grid.CFSource
open scoped Classical
variable {b m : ℕ}

/-- Effect of one coordinate derivative on the prefix through another slot. -/
private theorem cf9_prefix_bump31 (D : Vertex b m → ℤ) (t v : Vertex b m) (a : ℤ) :
    crossPrefix (bump D t a) v = crossPrefix D v - (if address t < address v then a else 0) := by
  classical
  have split_term (u : Vertex b m) :
      (if address u < address v then D u - (if t=u then a else 0) else 0) =
      (if address u < address v then D u else 0) -
        (if t=u then (if address t < address v then a else 0) else 0) := by
    by_cases h : t=u
    · subst u
      by_cases w : address t < address v <;> simp [w]
    · by_cases w : address u < address v <;> simp [h,w]
  have delta : (∑ u : Vertex b m, if t=u then (if address t < address v then a else 0) else 0) =
      (if address t < address v then a else 0) := by simp
  simp only [crossPrefix, bump, split_term, Finset.sum_sub_distrib, delta]

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

/-- One literal tensor term in CF p. 27. Both signs read the *initial* tensor.
The two maps apply the dual and coordinate partial to their actual factors. -/
def cf9OrderedColour31 (o : Weight.Labels I) (G : Graph b m) (D : Vertex b m → ℤ)
    (e : Slot b m) (c : Option I) : Module.End k (Space k I b m) :=
  Weight.χ k (axisDegree c - (1-axisDegree c)*crossPrefix D (.inl (G.src e))
    - axisDegree c*crossPrefix D (G.dst e)) •
      (operate (k:=k) (fun v => if v=Sum.inl (G.src e) then Grid.CFSource.dual o c else LinearMap.id)).comp
       (operate (k:=k) (fun v => if v=G.dst e then Grid.CFSource.coord o c else LinearMap.id))

/-- Literal action: not a separate application to each coefficient after multiplication. -/
theorem cf9OrderedColour_word31 [CharZero k] (o : Weight.Labels I) (G : Graph b m) (D : Vertex b m → ℤ)
    (e : Slot b m) (c : Option I) (v : Vertex b m → LP k I) :
    cf9OrderedColour31 o G D e c (word v) =
      Weight.χ k (axisDegree c - (1-axisDegree c)*crossPrefix D (.inl (G.src e))
        - axisDegree c*crossPrefix D (G.dst e)) •
      word (fun u => if u=Sum.inl (G.src e) then Grid.CFSource.dual o c (v u)
                     else if u=G.dst e then Grid.CFSource.coord o c (v u) else v u) := by
  rw [cf9OrderedColour31, LinearMap.smul_apply, LinearMap.comp_apply, operate_word, operate_word]
  apply congrArg (fun z : Space k I b m =>
    Weight.χ k (axisDegree c - (1-axisDegree c)*crossPrefix D (.inl (G.src e))
      - axisDegree c*crossPrefix D (G.dst e)) • z)
  apply congrArg (fun f : Vertex b m → LP k I => word f)
  funext u
  by_cases h : u=Sum.inl (G.src e)
  · subst u
    simp [Ne.symm (G.proper e)]
  · by_cases t : u=G.dst e <;> simp [h,t,G.proper e]

/-- Equality of endomorphisms, including an edge pointing to an earlier aerial.
The only prefix discrepancy is ε(1−ε) for that inversion, always even. -/
theorem cf9OrderedColour_eq31 (o : Weight.Labels I) (G : Graph b m) (D : Vertex b m → ℤ)
    (e : Slot b m) (c : Option I) :
    cf9OrderedColour31 (k:=k) o G D e c = tauOne o G D e c := by
  apply LinearMap.ext
  intro x
  symm
  simp only [tauOne, cf9OrderedColour31, liftAt, LinearMap.smul_apply, LinearMap.comp_apply,
    map_smul, smul_smul]
  congr 1
  simp only [← Weight.sign_sum, cf9_prefix_bump31]
  apply Weight.sign_congr
  by_cases t : address (G.dst e) < address (Sum.inl (G.src e) : Vertex b m)
  · simp only [if_pos t]
    cases c <;> simp only [axisDegree] <;> omega
  · simp only [if_neg t]
    cases c <;> simp only [axisDegree] <;> omega

/-- Ordered composition of the literal tensor partials of CF (9).  The list
is the *action order*, rightmost factor first in an ordinary operator product. -/
def cf9OrderedWord31 (o : Weight.Labels I) (G : Graph b m) (D : Vertex b m → ℤ) :
    List (Slot b m) → Module.End k (Space k I b m)
  | [] => LinearMap.id
  | e::l => ∑ c : Option I, (cf9OrderedWord31 o G (advance G D e c) l).comp
      (cf9OrderedColour31 o G D e c)

theorem cf9OrderedWord_eq31 (o : Weight.Labels I) (G : Graph b m) (D : Vertex b m → ℤ)
    (l : List (Slot b m)) : cf9OrderedWord31 (k:=k) o G D l = iterate o G D l := by
  induction l generalizing D with
  | nil => rfl
  | cons e l ih => simp only [cf9OrderedWord31,iterate,ih,cf9OrderedColour_eq31]

variable [CharZero k]

/-- Same labelled graph and both marked ends; this consumes the original
`read_original` rather than assuming a signed-family correspondence. -/
theorem cf9_original_graph_read31 (o : Weight.Labels I) (P : Palette k I)
    (G : Graph b m) (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) :
    finish (Relabel.project o)
        (cf9OrderedWord31 o G (degrees j w) (reverseSlots b m) (start o P j w)) =
      Weight.χ k (eulerMove o (profile j)) • product P G (stock (profile j))
        (exactDegree P j w) (sample o j w) (reverseSlots b m) := by
  rw [cf9OrderedWord_eq31]
  exact read_original G j (realization o P) w

/-- Actual coefficient on the canonical ordered frame, with exactly the
physical input mass when W is the normalized real configuration integral.
The form/Tau crossing count is displayed as the literal pairs of edges. -/
theorem fixedMomentRows_literal_CF9_31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (P : Palette k I) (a : Weight.Key I) (l : List (Weight.Key I)) (w : List (E P)) (y : E P) :
    (fixedMomentRows31 W o P (a::l) w) y =
      (P.basic.repr (∑ s : Top l.length w.length,
        ((W l.length w.length s) *
          Weight.χ k ((((∑ i : Fin (l.length+1), (Grid.deg ((a::l).get i)+1))-1) * (w.length:ℤ)) -
            (∑ t : Slot l.length w.length, ∑ u : Slot l.length w.length,
              if position t < position u then (1:ℤ) else 0))) •
          finish (Relabel.project o)
            (cf9OrderedWord31 o (frame s) (degrees (b:=l.length) (a::l).get w.get)
              (reverseSlots l.length w.length) (start o P (b:=l.length) (a::l).get w.get)))) y := by
  change (P.basic.repr (∑ s : Top l.length w.length,
    (W l.length w.length s * Weight.χ k (sign9 (b:=l.length) (a::l).get w.length)) •
      finish (Relabel.project o) (iterate o (frame s) (degrees (a::l).get w.get)
        (reverseSlots l.length w.length) (start o P (a::l).get w.get)))) y = _
  apply congrArg (fun x : Exterior k I => (P.basic.repr x) y)
  apply Finset.sum_congr rfl
  intro s _
  simp only [cf9OrderedWord_eq31, sign9, exchanges]

#check tensor_step
#check read_original
#check OrderingSign.framed_eq
#print axioms cf9OrderedColour_word31
#print axioms cf9OrderedColour_eq31
#print axioms cf9_original_graph_read31
#print axioms fixedMomentRows_literal_CF9_31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end