import HigherReconstruction.MBClean
import HigherReconstruction.LHMiddle
import Mathlib.Data.Finsupp.ToDFinsupp
import HigherReconstruction.HHBCNativeDown
import HigherReconstruction.LFSource
import HigherReconstruction.LTAnchor

/-! The actual middle vertices of the strict comparison paths.
The quotient here is literally At.boundaries.mkQ, on the precise
integer graded submodule of the dg algebra. No boundedness,
finite-dimensionality or choice of an augmentation is required. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
open ContactDescent.Small ContactDescent.Small.KoszulChoice
open ContactDescent.Small.SelectedCells ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open DiagonalTower DiagonalTensor HHBarMap.DGSide
open scoped Classical TensorProduct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4800
variable {k : Type} [Field k] (X : Live k)


def C : Cochain.{0,0} k where
  X n := X.val.W n
  d n := (X.val.d.comp (X.val.W n).subtype).codRestrict _
    (fun x => X.val.valid.shift x.property)
  dd _ x := Subtype.ext (X.val.valid.square x.val)

abbrev q (n : ℤ) : Cy X n →ₗ[k] COS.H X.val n :=
  (At.boundaries X.val.W X.val.d n).mkQ

def oneClass : COS.H X.val 0 := q X 0 (idCycle X)

theorem oneClass_ne : oneClass X ≠ 0 := unitClass X

theorem unit_section (n : ℤ) :
    ∃ s : COS.H X.val n →ₗ[k] Cy X n, (∀ x, q X n (s x) = x) ∧
      ∀ x, n = 0 → HEq x (oneClass X) → HEq (s x) (idCycle X) := by
  obtain ⟨s,hs⟩ := (q X n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (At.boundaries X.val.W X.val.d n).mkQ_surjective)
  have eq (x : COS.H X.val n) : q X n (s x) = x := LinearMap.congr_fun hs x
  by_cases e : n = 0
  · subst n
    obtain ⟨ell,_,at_e⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule k (COS.H X.val 0)) →ₗ[k] k)
      (by simpa using oneClass_ne X : oneClass X ∉ (⊥ : Submodule k (COS.H X.val 0))) 1
    refine ⟨s + ell.smulRight (idCycle X - s (oneClass X)),?_,?_⟩
    · intro x
      rw [LinearMap.add_apply,LinearMap.smulRight_apply,map_add,map_smul,map_sub,eq,eq,
        show q X 0 (idCycle X) = oneClass X from rfl,sub_self,smul_zero,add_zero]
    · intro x _ h
      rw [show x = oneClass X from eq_of_heq h,LinearMap.add_apply,
        LinearMap.smulRight_apply,at_e,one_smul,add_sub_cancel]
  · exact ⟨s,eq,fun _ h _ => False.elim (e h)⟩

def s (n : ℤ) := (unit_section X n).choose
theorem q_s (n : ℤ) (x : COS.H X.val n) : q X n (s X n x) = x :=
  (unit_section X n).choose_spec.1 x
theorem s_unit : s X 0 (oneClass X) = idCycle X :=
  eq_of_heq ((unit_section X 0).choose_spec.2 _ rfl HEq.rfl)

def iotaW (n : ℤ) : COS.H X.val n →ₗ[k] (C X).X n :=
  ((Cy X n).subtype.comp (s X n)).codRestrict (X.val.W n)
    (fun x => (s X n x).property.1)

def extend (n : ℤ) : X.val.T →ₗ[k] COS.H X.val n :=
  (q X n).exists_extend.choose

theorem extend_cycle (n : ℤ) (z : Cy X n) : extend X n z.val = q X n z :=
  LinearMap.congr_fun (q X n).exists_extend.choose_spec z

def piW (n : ℤ) : (C X).X n →ₗ[k] COS.H X.val n :=
  (extend X n).comp (X.val.W n).subtype

theorem ds (n : ℤ) (x : COS.H X.val n) : (C X).d n (iotaW X n x) = 0 :=
  Subtype.ext (show X.val.d (s X n x).val = 0 from (s X n x).property.2)

theorem pd (n : ℤ) (x : (C X).X n) : piW X (n+1) ((C X).d n x) = 0 := by
  let z : Cy X (n+1) := ⟨X.val.d x.val,X.val.valid.shift x.property,X.val.valid.square x.val⟩
  exact (extend_cycle X _ z).trans ((At.zero_iff z).mpr
    ⟨x.val,by rw [add_sub_cancel_right]; exact x.property,rfl⟩)

theorem ps (n : ℤ) (x : COS.H X.val n) : piW X n (iotaW X n x) = x :=
  (extend_cycle X _ (s X n x)).trans (q_s X n x)

theorem exactW (n : ℤ) (x : (C X).X (n+1)) (hx : (C X).d (n+1) x = 0)
    (hp : piW X (n+1) x = 0) : ∃ y, (C X).d n y = x := by
  let z : Cy X (n+1) := ⟨x.val,x.property,
    show X.val.d x.val = 0 from congrArg Subtype.val hx⟩
  obtain ⟨y,m,h⟩ := (At.zero_iff z).mp ((extend_cycle X _ z).symm.trans hp)
  rw [add_sub_cancel_right] at m
  exact ⟨⟨y,m⟩,Subtype.ext h⟩

#print axioms unit_section
#print axioms exactW

def t (n : ℤ) : (C X).X (n+1) →ₗ[k] (C X).X n :=
  liftD (C X) n - (iotaW X n).comp ((piW X n).comp (liftD (C X) n))

theorem t_at (n : ℤ) (x : (C X).X (n+1)) :
    t X n x = liftD (C X) n x - iotaW X n (piW X n (liftD (C X) n x)) := rfl

theorem td (n : ℤ) (x : (C X).X n) :
    (C X).d n (t X n ((C X).d n x)) = (C X).d n x := by
  rw [t_at,map_sub,ds,sub_zero,d_liftD]

theorem pi_t (n : ℤ) (x : (C X).X (n+1)) : piW X n (t X n x) = 0 := by
  rw [t_at,map_sub,ps,sub_self]

def kappa (n : ℤ) : (C X).X n →ₗ[k] (C X).X n :=
  LinearMap.id - (t X n).comp ((C X).d n) - (iotaW X n).comp (piW X n)

theorem kappa_at (n : ℤ) (x : (C X).X n) :
    kappa X n x = x - t X n ((C X).d n x) - iotaW X n (piW X n x) := rfl

theorem kappa_boundary (n : ℤ) (x : (C X).X (n+1)) :
    ∃ y, (C X).d n y = kappa X (n+1) x := by
  apply exactW X n
  · change (C X).d (n+1) (kappa X (n+1) x) = 0
    rw [kappa_at,map_sub,map_sub,td,ds,sub_self,sub_zero]
  · rw [kappa_at,map_sub,map_sub,pi_t,ps,sub_zero,sub_self]

def homotopy (n : ℤ) : (C X).X (n+1) →ₗ[k] (C X).X n :=
  (t X n).comp (kappa X (n+1))

theorem hom_at (n : ℤ) (x : (C X).X (n+1)) :
    homotopy X n x = t X n (kappa X (n+1) x) := rfl

theorem pi_hom (n : ℤ) (x : (C X).X (n+1)) :
    piW X n (homotopy X n x) = 0 := pi_t X n _

theorem hom_iota (n : ℤ) (x : COS.H X.val (n+1)) :
    homotopy X n (iotaW X (n+1) x) = 0 := by
  rw [hom_at,kappa_at,ds,ps,map_zero,sub_zero,sub_self,map_zero]

theorem d_hom (n : ℤ) (x : (C X).X (n+1)) :
    (C X).d n (homotopy X n x) = kappa X (n+1) x := by
  obtain ⟨y,e⟩ := kappa_boundary X n x
  rw [hom_at,← e,td]

theorem hom_d (n : ℤ) (x : (C X).X n) :
    homotopy X n ((C X).d n x) = t X n ((C X).d n x) := by
  rw [hom_at,kappa_at,(C X).dd,pd,map_zero,map_zero,sub_zero,sub_zero]

theorem deformation (n : ℤ) (x : (C X).X (n+1)) :
    (C X).d n (homotopy X n x) + homotopy X (n+1) ((C X).d (n+1) x) =
      x - iotaW X (n+1) (piW X (n+1) x) := by
  rw [d_hom,hom_d,kappa_at]
  abel

theorem hom_hom (n : ℤ) (x : (C X).X (n+1+1)) :
    homotopy X n (homotopy X (n+1) x) = 0 := by
  rw [hom_at X n,kappa_at,d_hom,pi_hom,map_zero,sub_zero,hom_at,sub_self,map_zero]

theorem contraction : LHSplit (C X) (COS.H X.val) (iotaW X) (piW X)
    (fun n => -(homotopy X n)) :=
  KoszulChoice.signed (C X) (COS.H X.val) (iotaW X) (piW X) (homotopy X)
    (ds X) (pd X) (ps X) (deformation X) (hom_iota X) (pi_hom X) (hom_hom X)

theorem withUnit (n : ℤ) :
    ∃ (I : Type) (b : Module.Basis I k (COS.H X.val n)),
      n = 0 → ∃ i, HEq (b i) (oneClass X) := by
  by_cases h : n = 0
  · subst n
    let a : LinearIndepOn k id {oneClass X} := LinearIndepOn.singleton k (oneClass_ne X)
    refine ⟨_,Module.Basis.extend a,fun _ =>
      ⟨⟨_,Module.Basis.subset_extend a (Set.mem_singleton (oneClass X))⟩,?_⟩⟩
    exact heq_of_eq (Module.Basis.extend_apply_self _ _)
  · exact ⟨_,Module.Free.chooseBasis k (COS.H X.val n),fun hn => (h hn).elim⟩

def idx (n : ℤ) := (withUnit X n).choose
def basis (n : ℤ) : Module.Basis (idx X n) k (COS.H X.val n) :=
  (withUnit X n).choose_spec.choose
def idIndex : idx X 0 :=
  ((withUnit X 0).choose_spec.choose_spec rfl).choose
theorem atId : basis X 0 (idIndex X) = oneClass X :=
  eq_of_heq ((withUnit X 0).choose_spec.choose_spec rfl).choose_spec

abbrev Lab := Sigma (idx X)
def unitLab : Lab X := ⟨0,idIndex X⟩
def g (a : Lab X) := a.1 - 1

def mark : Letters k (Lab X) ≃ₗ[k] (Π₀ n, COS.H X.val n) :=
  (sigmaFinsuppLequivDFinsupp k).trans
    (DFinsupp.mapRange.linearEquiv (fun n => (basis X n).repr.symm))

theorem mark_coeff (x : Letters k (Lab X)) (n : ℤ) (a : idx X n) :
    (basis X n).repr ((mark X x) n) a = x ⟨n,a⟩ := by
  let U : Letters k (Lab X) ≃ₗ[k] (Π₀ n, idx X n →₀ k) := sigmaFinsuppLequivDFinsupp k
  have e : (mark X x) n = (basis X n).repr.symm ((U x) n) := rfl
  rw [e,LinearEquiv.apply_symm_apply]
  rfl

theorem mark_single (n : ℤ) (a : idx X n) :
    mark X (Finsupp.single (⟨n,a⟩ : Lab X) 1) =
      DFinsupp.single n (basis X n a) := by
  apply DFinsupp.ext
  intro r
  apply (basis X r).repr.injective
  apply Finsupp.ext
  intro b
  rw [mark_coeff]
  by_cases h : r = n
  · subst r
    have hin : Function.Injective (fun x : idx X n => (⟨n,x⟩ : Lab X)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    rw [DFinsupp.single_eq_same,Module.Basis.repr_self,Finsupp.single_apply_left hin]
  · have e : (⟨n,a⟩ : Lab X) ≠ ⟨r,b⟩ := fun z => h (congrArg Sigma.fst z).symm
    rw [DFinsupp.single_eq_of_ne h,map_zero,Finsupp.single_apply,if_neg e,Finsupp.zero_apply]

theorem mark_unit :
    mark X (Finsupp.single (unitLab X) 1) = DFinsupp.single 0 (oneClass X) := by
  rw [unitLab,mark_single,atId]

def frame (m : Ops k (Lab X)) : Frame X where
  I := Lab X
  unit := unitLab X
  wt := g X
  d := insertionBar (g X) m
  mark := mark X

#print axioms contraction
#print axioms mark_single
#print axioms mark_unit
#print axioms s_unit
#print axioms frame
end HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
end

/-! A strictly unital transfer input only in one-output coordinates
for the original dg algebra and the actual section and projection.
The sign of the LH coderivations is global; later, a distinct grading
involution converts the raw unary from +d to −d and re-marks H. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
open ContactDescent.Small ContactDescent.Small.KoszulChoice
open ContactDescent.Small.SelectedCells ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open DiagonalTower DiagonalTensor HHBarMap.DGSide
open scoped Classical TensorProduct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4800
variable {k : Type} [Field k] (X : Live k)

open Characteristic.Unfold BarNormalizedDefect

/-- The raw dg rows in the LH convention are −P.plus.
This identity only involves the projection to cogenerators. -/
def SignedRows {A B : Type} (g : A → ℤ) (m : Ops k A) (n : Ops k B)
    (F : List A → Letters k B) : Prop :=
  ∀ w, w ≠ [] →
    taylor F (insertionBar g (-m) (word w)) = taylor (-n) (expand F (word w))

theorem row_chain {A B : Type} {g : A → ℤ} {h : B → ℤ} {m : Ops k A} {n : Ops k B}
    {F : List A → Letters k B}
    (grade : Graded g h F) (s : SignedRows g m n F) :
    (expand F).comp (insertionBar g m) = (insertionBar h n).comp (expand F) := by
  symm
  apply (corestrict_defect_iff F g h grade (insertion_odd g m) (insertion_odd h n)).mp
  apply HHBarMap.ext_word
  intro w
  rw [LinearMap.comp_apply,defect,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,map_sub,LinearMap.zero_apply]
  have left := LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion h n)
    (expand F (word w))
  have right := LinearMap.congr_fun (corestrict_expand F) (insertionBar g m (word w))
  rw [LinearMap.comp_apply] at left right
  rw [left,right]
  by_cases ww : w = []
  · subst w
    rw [expand_empty,← word_nil,taylor_word,insertionBar_word]
    simp [insertionSites,splits]
  have e := s w ww
  rw [Composable.signed_insert,LinearMap.neg_apply,map_neg,Composable.signed_taylor,
    LinearMap.neg_apply,neg_inj] at e
  exact sub_eq_zero.mpr e.symm

variable {X} (P : Coordinates X)

structure Answer where
  m : Ops k (Lab X)
  empty : m [] = 0
  zero : ∀ i, m [i] = 0
  deg : ∀ w a, a ∈ (m w).support → g X a = degree (g X) w + 1
  square : ∀ w, taylor (-m) (insertionBar (g X) (-m) (word w)) = 0
  unit : Unital (g X) (unitLab X) m
  up : List (Lab X) → Letters k P.I
  up_grade : Graded (g X) P.w up
  up_first : ∀ n i, up [⟨n,i⟩] = P.r.symm (s X n (basis X n i)).val
  up_high : ∀ w, unitLab X ∈ w → 2 ≤ w.length → up w = 0
  up_eq : SignedRows (g X) m P.plus up
  down : List P.I → Letters k (Lab X)
  down_grade : Graded P.w (g X) down
  down_first : ∀ i, down [i] =
    (mark X).symm (DFinsupp.single (P.deg i) (extend X (P.deg i) (P.b i)))
  down_high : ∀ w, P.u ∈ w → 2 ≤ w.length → down w = 0
  down_eq : SignedRows P.w P.plus m down

namespace Answer
variable {P} (a : Answer P)

theorem minimal : Minimal (g X) a.m := by
  have hm : Parity (g X) (g X) 1 a.m := by
    intro w i hi
    rw [a.deg w i hi]
  have e : (insertionBar (g X) a.m).comp (insertionBar (g X) a.m) = 0 := by
    apply (Smith.square_relative hm).detect rfl rfl
    rw [← LinearMap.comp_assoc,corestrict_insertion]
    apply HHBarMap.ext_word
    intro w
    have z := a.square w
    rw [Composable.signed_taylor,Composable.signed_insert,LinearMap.neg_apply,
      LinearMap.neg_apply,map_neg,neg_neg] at z
    exact z
  exact ⟨a.empty,a.zero,a.deg,fun w => LinearMap.congr_fun e (word w)⟩

theorem up_strict : Strict (unitLab X) P.u a.up := by
  refine ⟨?_,a.up_high⟩
  rw [unitLab,a.up_first,atId,s_unit,LinearEquiv.symm_apply_eq]
  exact P.actual_unit.symm

def sample (n : ℤ) : X.val.T →ₗ[k] Letters k (Lab X) :=
  (mark X).symm.toLinearMap.comp
    ((DFinsupp.lsingle n).comp (extend X n))

theorem sample_val (n : ℤ) (x : X.val.T) :
    sample (X:=X) n x = (mark X).symm (DFinsupp.single n (extend X n x)) := rfl

theorem down_on (n : ℤ) (x : X.val.T) (hx : x ∈ X.val.W n) :
    unary a.down (P.r.symm x) = sample (X:=X) n x := by
  rw [← P.b.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e : P.deg i = n := P.coeff n x hx i hi
  have he : P.r.symm (P.b i) = Finsupp.single i 1 := P.b.repr_self i
  rw [map_smul,map_smul,map_smul,he,unary_single,a.down_first,← sample_val,e]

theorem down_read (n : ℤ) (z : Cy X n) :
    unary a.down (P.r.symm z.val) =
      (mark X).symm (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z)) := by
  rw [a.down_on n z.val z.property.1,sample_val,extend_cycle]

theorem down_strict : Strict P.u (unitLab X) a.down := by
  refine ⟨?_,a.down_high⟩
  have e := a.down_read 0 (idCycle X)
  have v : P.r.symm (idCycle X).val = Finsupp.single P.u 1 :=
    P.r.symm_apply_eq.mpr P.actual_unit.symm
  rw [v,unary_single] at e
  exact e.trans ((mark X).symm_apply_eq.mpr (mark_unit X).symm)

def plusDown : PlusDown P (frame X a.m) where
  f := a.down
  strict := a.down_strict
  grade := a.down_grade
  chain := row_chain a.down_grade a.down_eq
  read := a.down_read

def phaseUp : Up P (frame X a.m).conjugate where
  s := s X
  mark := q_s X
  f := through a.up P.phaseArrow
  strict := Anchor.strict _ _ a.up_strict P.phase_strict
  grade := by
    apply word_read_grade
    intro i
    change (BarTriangular.project P.w i).comp (expand (through a.up P.phaseArrow)) =
      (expand (through a.up P.phaseArrow)).comp (BarTriangular.project (g X) i)
    rw [Anchor.bar,← LinearMap.comp_assoc,
      expand_commutes_project _ P.w P.w P.phase_graded,LinearMap.comp_assoc,
      expand_commutes_project _ (g X) P.w a.up_grade,LinearMap.comp_assoc]
  chain := Anchor.chain _ _ _ _ _
    (row_chain a.up_grade a.up_eq) P.phase_chain
  read u := by
    obtain ⟨n,b⟩ := u
    rw [← unary_single (through a.up P.phaseArrow) ⟨n,b⟩,Anchor.first,P.phase_unary,
      LinearMap.comp_apply,unary_single,a.up_first,
      P.phaseLin_grade n _ (s X n (basis X n b)).property.1,
      SplitRecord.signed_single (frame X a.m) (s X) ⟨n,b⟩ n (basis X n b)
        (mark_single X n b),incl_single]
    rfl

def fibre : Fibre P where
  frame := (frame X a.m).conjugate
  grade := by
    rintro ⟨n,b⟩
    change ∃ x : COS.H X.val (n - 1 + 1),
        Frame.signH X (mark X (Finsupp.single (⟨n,b⟩ : Lab X) 1)) =
          DFinsupp.single (n - 1 + 1) x
    rw [sub_add_cancel,mark_single,Frame.signH_single]
    exact ⟨_,rfl⟩
  m := a.m
  minimal := a.minimal
  unit := a.unit
  bar := rfl
  up := a.phaseUp
  down := PlusDown.asDown P (frame X a.m) a.plusDown

theorem same_lift (n : ℤ) (x : COS.H X.val n) :
    a.fibre.up.s n x = s X n x := rfl

theorem same_class (n : ℤ) (b : idx X n) :
    a.fibre.frame.mark (Finsupp.single (⟨n,b⟩ : Lab X) 1) =
      DFinsupp.single n (koszulSign k n • basis X n b) := by
  change Frame.signH X (mark X _) = _
  rw [mark_single,Frame.signH_single]

#print axioms minimal
#print axioms down_read
#print axioms phaseUp
#print axioms fibre
#print axioms same_lift
#print axioms same_class
end Answer

/-- A single instance of the cited strictly unital minimal-model and
reverse-transfer theorem on the displayed normalized contraction.
All three unary conditions here are actual maps, not cohomology comparisons. -/
def LHAt (X : Live k) (P : Coordinates X) : Prop :=
  LHSplit (C X) (COS.H X.val) (iotaW X) (piW X) (fun n => -(homotopy X n)) →
  (s X 0 (oneClass X) = idCycle X) → oneClass X ≠ 0 →
  (∀ n (z : Cy X n), extend X n z.val = q X n z) →
  Nonempty (Answer P)

theorem LHAt.use (a : LHAt X P) : Nonempty (Answer P) :=
  a (contraction X) (s_unit X) (oneClass_ne X) (extend_cycle X)

/-- Compatibility for the older *existential* panel. The chosen-row
version below will use the actual Answer instead of invoking choice
on a proposition saying that a packaged Fibre exists. -/
theorem old_exists (k : Type) [Field k]
    (d : ∀ (Y : Live k) (Q : Coordinates Y), LHAt Y Q) : LHInput k := by
  intro Y Q _ _ _ _ _ _ _
  exact ⟨(Classical.choice (LHAt.use Q (d Y Q))).fibre⟩

abbrev Family (k : Type) [Field k] := ∀ X : Live k, Answer (chosenBasis X)

def specified (k : Type) [Field k]
    (d : ∀ Y : Live k, LHAt Y (chosenBasis Y)) : Family k :=
  fun Y => Classical.choice (LHAt.use (chosenBasis Y) (d Y))

#print axioms LHAt.use
#print axioms old_exists
#print axioms specified
end HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
end


/-! The actual comparison across the two original pointed dg paths.
Passing through Classical.choice on Nonempty Fibre is sufficient for
mere existence but does not identify a prescribed intermediate Taylor
choice. Here all intermediate arrows and marks come from this single
family of concrete transfers. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 105000
set_option maxRecDepth 4300
variable {k : Type} [Field k] {X Y : Live k} (c : Family k)

def marks (Z : Live k) : Frame Z := (c Z).fibre.frame

def along {A B : AlgebraDG k} (p : COS.Zigzag A B)
    (ha : Nontrivial (COS.H A 0)) (hb : Nontrivial (COS.H B 0)) :
    Walk (marks c) (X:=⟨A,ha⟩) (Y:=⟨B,hb⟩) p := by
  induction p with
  | nil => exact Walk.nil ⟨A,ha⟩
  | @fwd B C p e ih =>
    let a : Live k := ⟨A,ha⟩
    let b := alongLive a p
    let z : Live k := ⟨C,hb⟩
    exact Walk.fwd (Y:=b) e (ih b.property) (c b).fibre.up (c z).fibre.down
  | @bwd B C p e ih =>
    let a : Live k := ⟨A,ha⟩
    let b := alongLive a p
    let z : Live k := ⟨C,hb⟩
    exact Walk.bwd (Y:=b) e (ih b.property) (c z).fibre.up (c b).fibre.down

def travel (p : COS.Zigzag X.val Y.val) : Walk (marks c) (X:=X) (Y:=Y) p :=
  along c p X.property Y.property

#print axioms marks
#print axioms along
#print axioms travel
end HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
end

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SplitRecord
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide Native
open scoped Classical
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 93000
set_option maxRecDepth 3900
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} (A : SplitRecord b J)
variable (live : Nontrivial (COS.H (Assemble.dg (HExt.model b false)) 0))
local notation "V" => (SplitRecord.origin (b:=b) live)
variable (c : NativeMiddle.Family k) {Y : Live k} {Q : Frame Y}
   (p : COS.Zigzag (Assemble.dg (HExt.model b false)) Y.val)
   {R : Coordinates Y} (v : PlusDown R Q)

def explicitCross : Cross (b:=b) live Q p :=
  ⟨NativeMiddle.marks c,NativeMiddle.travel (X:=V) (Y:=Y) c p,chosenBasis V,R,
   (c V).fibre.down,(c Y).fibre.up.reindex R,v⟩

theorem entry_rows :
    (explicitCross (b:=b) live c p v).enter.f =
      through (chosenBasis V).phaseArrow (c V).down := rfl

theorem exit_rows :
    R.take.comp (expand (explicitCross (b:=b) live c p v).leave.f) =
      (chosenBasis Y).take.comp (expand (through (c Y).up (chosenBasis Y).phaseArrow)) :=
  (c Y).fibre.up.reindex_all R

theorem exit_section :
    (explicitCross (b:=b) live c p v).leave.s = NativeMiddle.s Y := rfl

theorem end_corner :
    (A.crossed live (explicitCross (b:=b) live c p v)).stop.f =
      through R.phaseArrow v.f := rfl

#print axioms explicitCross
#print axioms entry_rows
#print axioms exit_rows
#print axioms exit_section
#print axioms end_corner
end HigherReconstruction.ContactDescent.Small.SplitRecord
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open HigherReconstruction.Periodic (cls unitCy)
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 145000
variable {k : Type} [Field k] {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → P k I} {b' : I' → P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)

variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)]
  (A : SplitRecord b J) (B : SplitRecord b' J')
  (M : Ops k h.rows.some.labels.Label)

open HHPrimitive.Anchor.Local

variable (D : NativeMiddle.Family k) (F : ShiftRows.Native.Projection h.rows.some M)
    (hm : ShiftRows.Native.Shape h.rows.some M)
variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N)

variable (p : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originT 0 2)
    (q : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originE 1 3)

def explicitLeft := h.leftSigned A M
  (SplitRecord.explicitCross (b:=b) h.live.1 D h.path₀
    (F.down h.rows.some.labels.originE (F.objectwise hm)))

def explicitRight := h.rightSigned B M
  (SplitRecord.explicitCross (b:=b') h.live.2 D h.path₁
    (F.down h.rows.some.labels.originT (F.objectwise hm)))

theorem selected_explicit
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT) :
    h.Original A B M L (h.rawCells M F hm L p q) (h.explicitLeft A M D F hm) ((h.explicitRight B M D F hm).insertCells (h.rawCells M F hm L p q)) ∧
    h.rows.some.GenuinePair ((h.explicitRight B M D F hm).insertCells (h.rawCells M F hm L p q)) L h.rows.some.labels.originE ∧
    h.rows.some.Binary M ∧
    Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M ∧
    ∀ i : ShiftRows.Slot.{0},
      (h.rows.some.shiftRow i).Valid h.rows.some.matrixIncidence h.rows.some.labels.degree
        (ShiftRows.orig i) i i.2.down
        (ShiftRows.negBit (i.2.down-1)) (ShiftRows.negBit (-i.2.down-1)) M := by
  have w : h.Original A B M L (h.rawCells M F hm L p q)
      (h.explicitLeft A M D F hm)
      ((h.explicitRight B M D F hm).insertCells (h.rawCells M F hm L p q)) :=
    h.selected_signed A B M
      (SplitRecord.explicitCross (b:=b) h.live.1 D h.path₀
        (F.down h.rows.some.labels.originE (F.objectwise hm)))
      (SplitRecord.explicitCross (b:=b') h.live.2 D h.path₁
        (F.down h.rows.some.labels.originT (F.objectwise hm)))
      L (h.rawCells M F hm L p q) (F.objectwise hm) layout
      ((p.push F hm.minimal).diagram (q.push F hm.minimal))
      ((p.push F hm.minimal).valid (q.push F hm.minimal) hm.minimal)
  have z : ContactDescent.Small.Minimal h.rows.some.labels.degree ((h.explicitRight B M D F hm).insertCells (h.rawCells M F hm L p q)).base := by
    rw [w.shared.2.1]
    exact hm.minimal
  refine ⟨w,(h.rows.some.pair_iff ((h.explicitRight B M D F hm).insertCells (h.rawCells M F hm L p q)) w.onT z).mpr ?_,F.binary hm.minimal,F.objectwise hm,F.shift hm.minimal⟩
  rw [w.shared.2.2]
  exact (p.push F hm.minimal).units (q.push F hm.minimal)

#print axioms explicitLeft
#print axioms explicitRight
#print axioms selected_explicit
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end
