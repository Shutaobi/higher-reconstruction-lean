import HigherReconstruction.PaperJoins.Sec031NativeMultisourceLaurent
import HigherReconstruction.PaperJoins.Sec031TrueOriginalPeeledPBWCoordinateIsMovingRawTag

/-! The original CF graph expansion retains its actual binding and
signs. Eta-free aerial inputs forbid every ordinary/period derivative,
hence every genuine graph has constant normalized Laurent coefficients.
This is not an assumed graph degree bound or another choice of Taylor map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow PolyComparison
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 2500

omit [Field K] [LinearOrder K] [Field k] [CharZero k] [Fintype I] in
/-- The real enumeration binds the number of ordinary outgoing arrows
at every aerial vertex to eta, exactly. -/
theorem actualEtaFreeColours33 (js : Fin (b+1) → Weight.Key I)
    (q : Index (profile js) m) (h : ∀ i, Weight.eta (js i).s = 0)
    (e : Slot b m) : q.val.2 e ≠ none := by
  intro he
  let G := frame q.val.1
  let i := G.src e
  have hm : e ∈ fibre G q.val.2 i none := by
    simp [fibre,outgoing,i,he]
  have hp := Finset.card_pos.mpr ⟨e,hm⟩
  have eq := (q.property i).2
  change ((fibre G q.val.2 i none).card : ℤ) = Weight.eta (js i).s at eq
  rw [h i] at eq
  omega

private theorem actualThetaIncomingPeriod33 {L : Type}
    (P : Palette k I) (c : L → Option I) (a : List L)
    (h : ∀ e ∈ a, c e ≠ none) (x : Exterior k I) (t : ℤ) :
    Laurent.incoming P (period k t • x) (a.map fun e => (flag (c e)).hit k) =
      period k t • Laurent.incoming P x (a.map fun e => (flag (c e)).hit k) := by
  induction a generalizing x with
  | nil => rfl
  | cons e l ih =>
    have he := h e List.mem_cons_self
    have hl : ∀ e' ∈ l, c e' ≠ none := fun e' hp => h e' (List.mem_cons_of_mem _ hp)
    cases hc : c e with
    | none => exact (he hc).elim
    | some i =>
      rw [List.map_cons,hc]
      change Laurent.incoming P (D k i (period k t • x)) _ =
        period k t • Laurent.incoming P (D k i x) _
      have hd : D k i (period k t • x) = period k t • D k i x :=
        (Graph.diff k i).map_smul _ _
      rw [hd]
      exact ih hl (D k i x)

private theorem actualThetaWedgePeriod33 {J L : Type} [DecidableEq J]
    (P : Palette k I) (c : L → Option I) (hc : ∀ e, c e ≠ none)
    (a : J → List L) (order : List J) (ho : order.Nodup)
    (v : J → Exterior k I) (z : J → ℤ) :
    Laurent.wedge P (fun j => (a j).map fun e => (flag (c e)).hit k)
          order (fun j => period k (z j) • v j) =
      period k (degreeSum order.toFinset z) •
        Laurent.wedge P (fun j => (a j).map fun e => (flag (c e)).hit k) order v := by
  induction order with
  | nil =>
    simp only [Laurent.wedge,List.map_nil,List.prod_nil,List.toFinset_nil,degreeSum,
      Finset.sum_empty,show period k 0 = 1 from rfl,one_smul]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp ho
    have hm : j ∉ l.toFinset := by simpa using hj
    change Laurent.incoming P (period k (z j) • v j) ((a j).map fun e => (flag (c e)).hit k) *
      Laurent.wedge P (fun j => (a j).map fun e => (flag (c e)).hit k) l
        (fun j => period k (z j) • v j) =
      period k (degreeSum (j::l).toFinset z) •
      (Laurent.incoming P (v j) ((a j).map fun e => (flag (c e)).hit k) *
      Laurent.wedge P (fun j => (a j).map fun e => (flag (c e)).hit k) l v)
    rw [actualThetaIncomingPeriod33 P c (a j) (fun e _ => hc e),ih hl,
      smul_mul_assoc,mul_smul_comm,←mul_smul,periods]
    simp only [degreeSum,List.toFinset_cons,Finset.sum_insert hm]

/-- The true bound term9 at arbitrary integral input powers factors
through one common coefficient when all aerial keys are eta-free.
The actual decorated frame, multiplicity and raw scalar do not change. -/
theorem originalEtaFreeRaw9Retuned33
    (o : Weight.Labels I) (P : Palette k I) (js : Fin (b+1) → Weight.Key I)
    (w : Fin m → E P) (μ : Measure K k b m) (q : Index (profile js) m)
    (h : ∀ i, Weight.eta (js i).s = 0) (z : Vertex b m → ℤ) :
    Unsuspend.term9 o P (retuneKeys js z) (retuneGround P w z) μ q.val.1 q.val.2 =
      period k (degreeSum Finset.univ z) • fixedRead o P js w μ q (bare o P js w) := by
  rw [raw9_retuned o P js w μ q z]
  unfold fixedRead
  change rawScalar o P js w μ q •
    Laurent.wedge P (fun j => (arrival (frame q.val.1) j).map fun e => (flag (q.val.2 e)).hit k)
      (vertices b m) (fun v => period k (z v) • bare o P js w v) = _
  rw [actualThetaWedgePeriod33 P q.val.2 (actualEtaFreeColours33 js q h)
    (arrival (frame q.val.1)) (vertices b m) (vertices_unique (b:=b) (m:=m)) (bare o P js w) z,
    vertices_complete,smul_comm]
  rfl

/-- The normalized coefficient of the ORIGINAL graph sum is independent
of all ground powers, including negative powers; the original source
powers are left untouched. -/
theorem originalEtaFreeRaw9GroundCoefficient33
    (o : Weight.Labels I) (P : Palette k I) (A : Star.Analytic K k)
    (js : Fin (b+1) → Weight.Key I) (h : ∀ i, Weight.eta (js i).s = 0)
    (w : Fin m → E P) (a : E P) :
    ∃ c : k, ∀ t : Fin m → ℤ,
      P.basic.repr (Unsuspend.sum9 o P js (fun i => ((w i).1,t i)) (A.volumes b m))
        (a.1,a.2+∑ i,t i) = c := by
  let r : ℤ := ∑ i,(js i).r
  let x : Exterior k I := ∑ q : Index (profile js) m,
    fixedRead o P js w (A.volumes b m) q (bare o P js w)
  refine ⟨P.basic.coord (a.1,a.2-r) x,?_⟩
  intro t
  let v : Vertex b m → ℤ := Sum.elim (fun i => (js i).r) t
  have hr : retuneKeys js v = js := by
    funext i
    change {js i with r := (js i).r} = js i
    cases js i
    rfl
  have hv : degreeSum Finset.univ v = r+∑ i,t i := by
    simp [degreeSum,v,r,Fintype.sum_sum_type]
  let y := Unsuspend.sum9 o P js (fun i => ((w i).1,t i)) (A.volumes b m)
  have e : y = period k (r+∑ i,t i) • x := by
    unfold y Unsuspend.sum9 x
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have hq := originalEtaFreeRaw9Retuned33 o P js w (A.volumes b m) q h v
    rw [hr,hv] at hq
    exact hq
  have e' : period k (-(r+∑ i,t i)) • y = x := by
    rw [e,←mul_smul,periods,neg_add_cancel,show period k 0=1 from rfl,one_smul]
  have hc := congrArg (P.basic.coord (a.1,a.2-r)) e'
  rw [actualPeeledCoordAtMovingTag31] at hc
  have idx : a.2-r+(r+∑ i,t i)=a.2+∑ i,t i := by ring
  rw [idx] at hc
  exact hc

#print axioms actualEtaFreeColours33
#print axioms originalEtaFreeRaw9Retuned33
#print axioms originalEtaFreeRaw9GroundCoefficient33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
