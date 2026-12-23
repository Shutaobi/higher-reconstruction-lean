import HigherReconstruction.PaperJoins.Sec031NativeCFTargetWord
import HigherReconstruction.OddRoofCFProject

/-! A CF polynomial coefficient in the *literal* variables (u,ϑᵢ), not
a further abstract incoming operator. The slot's residual dual monomial
is unrestricted throughout: its ξᵤ need not retain a factor of u. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.OddLaurent
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped Classical
set_option maxHeartbeats 650000

abbrev CF9PBW31 (k I : Type) [Zero k] := (ℕ × Finset I) →₀ k

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

/-- Word evaluation on the usual ordered monomial u^r ϑ_S. Reading from
the first arrival to the last, ∂ᵤ multiplies by the current exponent;
the odd left derivative counts earlier surviving letters solely in S. -/
def CF9PBW_word31 (k : Type) [Field k] (o : Weight.Labels I) :
    List (Option I) → ℕ → Finset I → CF9PBW31 k I
  | [], r, S => Finsupp.single (r,S) 1
  | none::_, 0, _ => 0
  | none::l, r+1, S => (((r+1 : ℕ):ℤ):k) • CF9PBW_word31 k o l r S
  | some i::l, r, S => if i ∈ S then
      Weight.χ k (Weight.belowCount o (some i) (S.map Function.Embedding.some):ℤ) •
        CF9PBW_word31 k o l r (S.erase i) else 0

variable [CharZero k]

/-- Paper PBW coordinates realized in the existing joint basis, using only
the nonnegative u part. Scalars and the induced vector are not free data. -/
def CF9PBW_realize31 (o : Weight.Labels I) : CF9PBW31 k I →ₗ[k] Exterior k I :=
  Finsupp.linearCombination k fun p : ℕ × Finset I => HigherReconstruction.OddRoof.DiscChart.Weight.CellLink.joint o k ((p.1:ℤ),p.2)

private theorem CF9PBW_single31 (o : Weight.Labels I) (p : ℕ × Finset I) (c : k) :
    CF9PBW_realize31 o (Finsupp.single p c) = c • HigherReconstruction.OddRoof.DiscChart.Weight.CellLink.joint o k ((p.1:ℤ),p.2) := by
  rw [CF9PBW_realize31,Finsupp.linearCombination_single]

private def CF9_slot_word31 {T : Type*} (o : Weight.Labels I) (colour : T → Option I) :
    List T → LP k I →ₗ[k] LP k I
  | [] => LinearMap.id
  | e::l => (CF9_slot_word31 o colour l).comp (Grid.CFSource.coord o (colour e))

omit [Fintype I] [CharZero k] in
private theorem CF9_slot_fold31 {T : Type*} (o : Weight.Labels I) (colour : T → Option I)
    (l : List T) (x : LP k I) : l.foldl (fun z e => Grid.CFSource.coord o (colour e) z) x =
      CF9_slot_word31 o colour l x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => exact ih ((Grid.CFSource.coord o (colour e)) x)

private theorem CF9_PBW_generator_word31 {T : Type*} (o : Weight.Labels I) (P : Palette k I)
    (colour : T → Option I) (l : List T) (a : Option I → ℕ) (r : ℕ) (S : Finset I) :
    CF9_slot_word31 o colour l (Relabel.slot o a (HigherReconstruction.OddRoof.DiscChart.Weight.CellLink.joint o k ((r:ℤ),S))) =
      Relabel.slot o a (CF9PBW_realize31 o (CF9PBW_word31 k o (l.map colour) r S)) := by
  induction l generalizing r S with
  | nil => simp [CF9_slot_word31,CF9PBW_word31,CF9PBW_single31]
  | cons e l ih =>
    rw [CF9_slot_word31,LinearMap.comp_apply,List.map_cons]
    cases he : colour e with
    | none =>
      rw [Relabel.coord_u o P,Relabel.du_joint o P]
      cases r with
      | zero => simp [CF9PBW_word31]
      | succ r =>
        have hper : ((r.succ:ℕ):ℤ)-1 = (r:ℤ) := by omega
        change CF9_slot_word31 o colour l (Relabel.slot o a
            ((((r.succ:ℕ):ℤ):k) • HigherReconstruction.OddRoof.DiscChart.Weight.CellLink.joint o k (((r.succ:ℕ):ℤ)-1,S))) = _
        rw [hper,CF9PBW_word31,map_smul,map_smul,ih,map_smul,map_smul]
    | some i =>
      rw [Relabel.coord_theta o,Relabel.theta_joint o k,CF9PBW_word31]
      by_cases h : i ∈ S
      · simp only [if_pos h,map_smul,ih]
      · simp only [if_neg h,map_zero]

/-- All finite homogeneous or nonhomogeneous physical polynomial coefficients
and the actual, unchanged order of arrivals. No hypothesis of (7) or (9). -/
theorem CF9_paper_coordinates_original_word31 {T : Type*} (o : Weight.Labels I) (P : Palette k I)
    (colour : T → Option I) (l : List T) (a : Option I → ℕ) (f : CF9PBW31 k I) :
    l.foldl (fun z e => Grid.CFSource.coord o (colour e) z)
      (Relabel.slot o a (CF9PBW_realize31 o f)) =
    Relabel.slot o a (CF9PBW_realize31 o (Finsupp.linearCombination k
      (fun p : ℕ × Finset I => CF9PBW_word31 k o (l.map colour) p.1 p.2) f)) := by
  rw [CF9_slot_fold31]
  let j := CF9PBW_realize31 (k:=k) o
  let z := (Relabel.slot o a).comp j
  have h : (CF9_slot_word31 (k:=k) o colour l).comp z = z.comp
      (Finsupp.linearCombination k
        (fun p : ℕ × Finset I => CF9PBW_word31 k o (l.map colour) p.1 p.2)) := by
    apply Finsupp.lhom_ext
    rintro ⟨r,S⟩ c
    simp only [z,j,LinearMap.comp_apply,CF9PBW_single31,Finsupp.linearCombination_single,map_smul]
    exact congrArg (fun v : LP k I => c • v) (CF9_PBW_generator_word31 o P colour l a r S)
  exact LinearMap.congr_fun h f

/-- A genuine original term9 column followed by its actual augmentation. -/
theorem CF9_paper_coordinates_original_augmented_column31 {b m : ℕ} (o : Weight.Labels I)
    (P : Palette k I) (js : Fin (b+1) → Weight.Key I) (q : Index (profile js) m)
    (t : Vertex b m) (a : Option I → ℕ) (f : CF9PBW31 k I) :
    Relabel.project o ((arrival (frame q.val.1) t).foldl (fun z e => Grid.CFSource.coord o (q.val.2 e) z)
      (Relabel.slot o a (CF9PBW_realize31 o f))) =
    if a = 0 then CF9PBW_realize31 o (Finsupp.linearCombination k
      (fun p : ℕ × Finset I => CF9PBW_word31 k o ((arrival (frame q.val.1) t).map q.val.2) p.1 p.2) f) else 0 := by
  rw [CF9_paper_coordinates_original_word31 o P,Relabel.project_slot]

#print axioms CF9_paper_coordinates_original_word31
#print axioms CF9_paper_coordinates_original_augmented_column31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end