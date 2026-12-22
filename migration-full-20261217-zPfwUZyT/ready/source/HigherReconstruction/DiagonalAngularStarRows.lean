import HigherReconstruction.DiagonalAngularStarSum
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

/- The same list of decorated graphs at every Laurent exponent. The only
   choice is the enumeration of the derivatives and input exterior word.
   Both the analytic field and the volume functionals are absent here. -/
inductive Spec (B : Palette k I) (o : Weight.Labels I) (n : ℕ) :
    Weight.Key I → List (Decorated B 0 n) → Prop
  | off {N} (m : Cell I N) (b : ℤ × Finset I) (ne : n ≠ N) :
      Spec B o n (key m b) []
  | on (m : Cell I n) (b : ℤ × Finset I) :
      Spec B o n (key m b) (stars B m (Cut.reorderEuler o (key m b)))

omit [CharZero k] in
theorem exists_rows (s : Finset (Option I)) (e : I →₀ ℕ) (n : ℕ) :
    ∃ l : List (Decorated B 0 n), ∀ r : ℤ, Spec B o n ⟨s,r,e⟩ l := by
  obtain ⟨⟨⟨N,m⟩,b⟩,ha⟩ := Weight.CellLink.decode_surjective (I:=I) ⟨s,0,e⟩
  change key m b = (⟨s,0,e⟩ : Weight.Key I) at ha
  have hs : Weight.CellLink.tag (m.count none) b.2 = s := congrArg Weight.Key.s ha
  have he : Weight.CellLink.idx m = e := congrArg Weight.Key.e ha
  subst s e
  by_cases h : n = N
  · subst N
    refine ⟨stars B m (Cut.reorderEuler o (key m b)), fun r => ?_⟩
    have hr := Spec.on (B:=B) (o:=o) (n:=n) m (r + (m.count none:ℤ),b.2)
    simpa only [key,add_sub_cancel_right,Cut.reorderEuler] using hr
  · refine ⟨[], fun r => ?_⟩
    have hr := Spec.off (B:=B) (o:=o) (n:=n) m (r + (m.count none:ℤ),b.2) h
    simpa only [key,add_sub_cancel_right] using hr

def raw (s : Finset (Option I)) (e : I →₀ ℕ) (n : ℕ) :=
  (exists_rows B o s e n).choose

omit [CharZero k] in
theorem raw_spec (j : Weight.Key I) (n : ℕ) : Spec B o n j (raw B o j.s j.e n) :=
  (exists_rows B o j.s j.e n).choose_spec j.r

omit [CharZero k] in
theorem bound (js : Fin 1 → Weight.Key I) (G : Decorated B 0 n)
    (hG : G ∈ raw B o (js 0).s (js 0).e n) : Binding js G := by
  have h := raw_spec B o (js 0) n
  have e : js = fun _ => js 0 := funext fun i => congrArg js (Subsingleton.elim _ _)
  rw [e]
  generalize js 0 = j at h hG ⊢
  generalize raw B o j.s j.e n = l at h hG
  cases h with
  | off _ _ _ => exact (List.not_mem_nil hG).elim
  | on m b => exact stars_binding B m _ b G hG

def rows (js : Fin 1 → Weight.Key I) (n : ℕ) : List (Atom B js n) :=
  (raw B o (js 0).s (js 0).e n).attach.map
    (fun t => ⟨t.val,bound B o js t.val t.property⟩)

omit [CharZero k] in
theorem raw_rows (js : Fin 1 → Weight.Key I) (n : ℕ) :
    (rows B o js n).map Subtype.val = raw B o (js 0).s (js 0).e n := by
  rw [rows,List.map_map]
  exact List.attach_map_subtype_val _

omit [CharZero k] in
theorem stable (js js' : Fin 1 → Weight.Key I)
    (hs : ∀ i, (js i).s = (js' i).s) (he : ∀ i, (js i).e = (js' i).e) (n : ℕ) :
    (rows B o js n).map Subtype.val = (rows B o js' n).map Subtype.val := by
  rw [raw_rows,raw_rows,hs,he]

#print axioms exists_rows
#print axioms raw_spec
#print axioms bound
#print axioms raw_rows
#print axioms stable

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

