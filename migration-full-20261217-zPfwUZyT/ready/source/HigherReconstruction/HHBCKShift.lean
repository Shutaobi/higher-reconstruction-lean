import HigherReconstruction.HHBCKCanonical
import HigherReconstruction.HHBCKSpace
import HigherReconstruction.HHBCLocalizedExt

/-! Literal concentrated target shifted by p, and the actual normal bar
object with its independent grading. No new grading data on an arbitrary
resolution is inferred. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory HHArityCone BarCoderivation
universe u
variable {k A R Q S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S) (W : RightAct k R T)

def shiftTarget (p : ℤ) : Target P T where
  action := (concentrated P W).action
  δ := 0
  weight i := (concentrated P W).weight (i+p)
  square _ := rfl
  δ_grade _ _ _ := Submodule.zero_mem _
  act_grade i x hx a := by
    have h := (concentrated P W).act_grade (i+p) x hx a
    simpa only [add_right_comm i p] using h
  leibniz i x hx q := by
    change (0:T) = W.act (P.π q) 0 + koszulSign k i • W.act (P.π (P.dQ q)) x
    simp only [P.π_dQ,map_zero,LinearMap.zero_apply,smul_zero,add_zero]

def shiftObj (p : ℤ) : Obj P where
  V := T
  dg := shiftTarget P W p
  spans := by
    apply top_unique
    have e : (shiftTarget P W p).weight (-p) = ⊤ := by simp [shiftTarget,concentrated]
    rw [← e]
    exact le_iSup (shiftTarget P W p).weight (-p)
  independent := by
    have h : (shiftTarget P W p).weight =
        fun i : ℤ => if i = -p then (⊤ : Submodule k T) else ⊥ := by
      funext i
      change (if i+p=0 then (⊤ : Submodule k T) else ⊥) = if i = -p then ⊤ else ⊥
      simp only [show i+p=0 ↔ i = -p by omega]
    rw [h]
    exact one_grade_indep (-p)

variable {P U W}
variable (Y : Resolution P U) (hY : iSupIndep Y.dg.weight)
local notation "Cz" => (fun p => LinearMap.ker (resolvedD Y W (p+1)))
local notation "Bd" => (fun p => LinearMap.range (LinearSystem.boundary (linearResolved Y W) p))

def cycleToClosed (p : ℤ)
    (f : LinearMap.ker ((linearResolved Y W).d (p+1))) :
    Closed (resolutionObj Y hY) (shiftObj P W (p+1)) where
  f := f.val.val
  graded := ⟨f.val.property.1,fun i x hx => by
    change f.val.val x ∈ (if (i+0)+(p+1)=0 then (⊤ : Submodule k T) else ⊥)
    by_cases e : i = -(p+1)
    · have hz : (i+0)+(p+1)=0 := by omega
      simp only [if_pos hz,Submodule.mem_top]
    · have ez := f.val.property.2 i e x hx
      rw [ez]
      exact Submodule.zero_mem _⟩
  chain x := (LocalizationBoundary.actual_cycle_iff Y W p f.val |>.mp f.property x).symm

def closedToCycle (p : ℤ) (f : Closed (resolutionObj Y hY) (shiftObj P W (p+1))) :
    LinearMap.ker ((linearResolved Y W).d (p+1)) := by
  let a : resolvedCochains Y W (p+1) :=
    ⟨f.f,f.graded.1,fun i hi x hx => by
      have hg := f.graded.2 i x hx
      change f.f x ∈ (if (i+0)+(p+1)=0 then (⊤ : Submodule k T) else ⊥) at hg
      have ne : (i+0)+(p+1)≠0 := by omega
      simpa only [if_neg ne,Submodule.mem_bot] using hg⟩
  exact ⟨a,(LocalizationBoundary.actual_cycle_iff Y W p a).mpr (fun x => (f.chain x).symm)⟩

theorem cycle_closed_round (p : ℤ) (f : LinearMap.ker ((linearResolved Y W).d (p+1))) :
    closedToCycle Y hY p (cycleToClosed Y hY p f) = f :=
  Subtype.ext (Subtype.ext rfl)

theorem closed_cycle_round (p : ℤ)
    (f : Closed (resolutionObj Y hY) (shiftObj P W (p+1))) :
    cycleToClosed Y hY p (closedToCycle Y hY p f) = f := Closed.ext rfl

/-- For T concentrated, an actual null-homotopy is exactly the maps out of
the degree p−1 fibre in the resolved complex. -/
theorem cycle_null_iff (p : ℤ)
    (f : LinearMap.ker ((linearResolved Y W).d (p+1))) :
    (∃ g : resolvedCochains Y W p, ∀ x : Y.X, f.val.val x = g.val (Y.dg.δ x)) ↔
    Closed.Homotopic (cycleToClosed Y hY p f) zeroClosed := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g.val,⟨g.property.1,fun i x hx => ?_⟩,fun x => ?_⟩
    · change g.val x ∈ (if (i+(-1))+(p+1)=0 then (⊤ : Submodule k T) else ⊥)
      by_cases z : i = -p
      · have hz : (i+(-1))+(p+1)=0 := by omega
        simp [hz]
      · rw [g.property.2 i z x hx]
        exact Submodule.zero_mem _
    · change f.val.val x - 0 = 0 + g.val (Y.dg.δ x)
      simpa using hg x
  · rintro ⟨g,hg,e⟩
    refine ⟨⟨g,hg.1,fun i hi x hx => ?_⟩,fun x => ?_⟩
    · have t := hg.2 i x hx
      change g x ∈ (if (i+(-1))+(p+1)=0 then (⊤ : Submodule k T) else ⊥) at t
      have hz : (i+(-1))+(p+1)≠0 := by omega
      simpa [hz] using t
    · have t := e x
      change f.val.val x - 0 = (0:T) + (show T from g (Y.dg.δ x)) at t
      simpa using t

theorem cycle_class_eq_iff (p : ℤ) (f g : Cz p) :
    asClass (cycleToClosed Y hY p f) = asClass (cycleToClosed Y hY p g) ↔
      f-g ∈ Bd p := by
  rw [class_eq_iff,LocalizationBoundary.actual_boundary_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨⟨a,ha.1,fun i hi x hx => ?_⟩,fun x => ?_⟩
    · have h := ha.2 i x hx
      change a x ∈ (if (i+(-1))+(p+1)=0 then (⊤ : Submodule k T) else ⊥) at h
      have hz : (i+(-1))+(p+1)≠0 := by omega
      simpa [hz] using h
    · have h := he x
      change f.val.val x - g.val.val x = (0:T) + (show T from a (Y.dg.δ x)) at h
      simpa only [zero_add] using h
  · rintro ⟨a,ha⟩
    refine ⟨a.val,⟨a.property.1,fun i x hx => ?_⟩,fun x => ?_⟩
    · change a.val x ∈ (if (i+(-1))+(p+1)=0 then (⊤ : Submodule k T) else ⊥)
      by_cases z : i = -p
      · have hz : (i+(-1))+(p+1)=0 := by omega
        simp [hz]
      · rw [a.property.2 i z x hx]
        exact Submodule.zero_mem _
    · change f.val.val x - g.val.val x = 0 + a.val (Y.dg.δ x)
      rw [zero_add]
      exact ha x

def cohomToK (p : ℤ) :
    (linearResolved Y W).H p → (resolutionObj Y hY ⟶ shiftObj P W (p+1)) :=
  Quotient.lift (fun f => asClass (cycleToClosed Y hY p f)) (fun f g r =>
    (cycle_class_eq_iff Y hY p f g).mpr ((Submodule.quotientRel_def _).mp r))

theorem cohomToK_bijective (p : ℤ) : Function.Bijective (cohomToK (W:=W) Y hY p) := by
  constructor
  · intro x y
    obtain ⟨f,rfl⟩ := (Bd p).mkQ_surjective x
    obtain ⟨g,rfl⟩ := (Bd p).mkQ_surjective y
    exact fun e => (Submodule.Quotient.eq _).mpr ((cycle_class_eq_iff Y hY p f g).mp e)
  · intro a
    induction a using Quotient.inductionOn with
    | _ g =>
      refine ⟨(Bd p).mkQ (closedToCycle Y hY p g),?_⟩
      change asClass (cycleToClosed Y hY p (closedToCycle Y hY p g)) = _
      rw [closed_cycle_round]
      rfl

def cohomToDerived (p : ℤ) :
    (linearResolved Y W).H p ≃
      ((L P).obj (concentratedObj P U) ⟶ (L P).obj (shiftObj P W (p+1))) :=
  (Equiv.ofBijective _ (cohomToK_bijective (W:=W) Y hY p)).trans
    (additionlessLocalizedRead Y hY (shiftObj P W (p+1)) (resolution_read Y hY _))

#print axioms cycle_closed_round
#print axioms cycle_null_iff
#print axioms cohomToK_bijective
#print axioms cohomToDerived
end HigherReconstruction.HHBarMap.LiteralK
end
