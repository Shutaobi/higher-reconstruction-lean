import HigherReconstruction.PaperJoins.Sec025COSDJCearlyAfterFormalB
import HigherReconstruction.PaperJoins.Sec025COSBareLinearFixedHomInjective
/-! Requires the original C18 actual_context_preserves_span21 and the
formal Sec025COSBareLinearFixedHomInjective. Its source is the same
colored paste, with no map of unital algebras out of any global reader. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def actualPasteLinear21 (k : Type) [Field k] (H : Incidence A O) (i j t : O) :
    (Macro H i j →₀ k) →ₗ[k] (Macro H j t →₀ k) →ₗ[k] (Macro H i t →₀ k) :=
  Finsupp.linearCombination k (fun P : Macro H i j =>
    Finsupp.lmapDomain k k (fun Y : Macro H j t => paste P Y))

private theorem atomLeft21 {i j t : O} (P : Macro H i j) (c : k) (y : Macro H j t →₀ k) :
    actualPasteLinear21 k H i j t (Finsupp.single P c) y =
      c • (Finsupp.lmapDomain k k (fun Y : Macro H j t => paste P Y)) y :=
  congrArg (fun f : (Macro H j t →₀ k) →ₗ[k] (Macro H i t →₀ k) => f y)
    (Finsupp.linearCombination_single
      (v:=fun P : Macro H i j => Finsupp.lmapDomain k k (fun Y : Macro H j t => paste P Y)) k c P)

private theorem atomRightOne21 {i j t : O} (x : Macro H i j →₀ k) (T : Macro H j t) :
    actualPasteLinear21 k H i j t x (Finsupp.single T 1) =
      (Finsupp.lmapDomain k k (fun P : Macro H i j => paste P T)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | single P c =>
    simp only [atomLeft21,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Finsupp.smul_single']
    change Finsupp.single (paste P T) (c*1)=Finsupp.single (paste P T) c
    rw [mul_one]

theorem actualPasteLinear_bareRead21 {J : ℤ → Type} (e : A → Sigma J) {i j t : O}
    (x : Macro H i j →₀ k) (y : Macro H j t →₀ k) :
    bareLinear k e i t (actualPasteLinear21 k H i j t x y)=bareLinear k e i j x * bareLinear k e j t y := by
  have atom {s r : O} (P : Macro H s r) (c : k) :
      bareLinear k e s r (Finsupp.single P c)=c • bareRead k e P :=
    Finsupp.linearCombination_single (v:=fun p : Macro H s r => bareRead k e p) k c P
  have fixedL (P : Macro H i j) :
      bareLinear k e i t ((Finsupp.lmapDomain k k (fun T : Macro H j t => paste P T)) y)=
        bareRead k e P * bareLinear k e j t y := by
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero,mul_zero]
    | add a b ha hb => simp only [map_add,mul_add,ha,hb]
    | single T c =>
      rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,atom,atom,bareRead_paste,mul_smul_comm]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero,LinearMap.zero_apply,zero_mul]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,add_mul]
  | single P c => rw [atomLeft21,map_smul,fixedL,atom,smul_mul_assoc]

private theorem pasteNil21 {i j : O} (P : Macro H i j) : paste P (empty H j)=P :=
  Subtype.ext (List.append_nil P.val)

private theorem nilPaste21 {i j : O} (P : Macro H i j) : paste (empty H i) P=P :=
  Subtype.ext rfl

private theorem stableOnRight21 (W : Objectwise H g u m) {i j t : O} (x : Macro H i j →₀ k)
    (y : Macro H j t →₀ k) (hy : y∈unitSpan W j t) :
    actualPasteLinear21 k H i j t x y ∈ unitSpan W i t := by
  let S:=unitSpan W i t
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,LinearMap.zero_apply]; exact S.zero_mem
  | add x z hx hz => rw [map_add,LinearMap.add_apply]; exact S.add_mem hx hz
  | single P c =>
    rw [atomLeft21]
    apply S.smul_mem
    simpa only [pasteNil21] using actual_context_preserves_span21 W P (empty H t) y hy

private theorem stableOnLeft21 (W : Objectwise H g u m) {i j t : O} (x : Macro H i j →₀ k)
    (hx : x∈unitSpan W i j) (y : Macro H j t →₀ k) :
    actualPasteLinear21 k H i j t x y ∈ unitSpan W i t := by
  let S:=unitSpan W i t
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add y z hy hz => rw [map_add]; exact S.add_mem hy hz
  | single T c =>
    have sc : Finsupp.single T c=c • Finsupp.single T (1:k) := by
      rw [Finsupp.smul_single']
      change Finsupp.single T c=Finsupp.single T (c*1)
      rw [mul_one]
    rw [sc,map_smul,atomRightOne21]
    apply S.smul_mem
    simpa only [nilPaste21] using actual_context_preserves_span21 W (empty H i) T x hx

private def rightQuot21 (W : Objectwise H g u m) {i j t : O} (x : Macro H i j →₀ k) :
    ((Macro H j t →₀ k) ⧸ unitSpan W j t) →ₗ[k] ((Macro H i t →₀ k) ⧸ unitSpan W i t) :=
  (unitSpan W j t).liftQ ((unitSpan W i t).mkQ.comp (actualPasteLinear21 k H i j t x))
    (by
      intro y hy
      exact (Submodule.Quotient.mk_eq_zero (unitSpan W i t)).mpr (stableOnRight21 W x y hy))

/-- Composition i←j, j←t in the actual original quotient, linear in BOTH inputs. -/
def actualOriginalQuotPaste21 (W : Objectwise H g u m) (i j t : O) :
    ((Macro H i j →₀ k) ⧸ unitSpan W i j) →ₗ[k]
    ((Macro H j t →₀ k) ⧸ unitSpan W j t) →ₗ[k] ((Macro H i t →₀ k) ⧸ unitSpan W i t) := by
  let S:=unitSpan W i t
  let F:=actualPasteLinear21 k H i j t
  let L : (Macro H i j →₀ k) →ₗ[k] (((Macro H j t →₀ k) ⧸ unitSpan W j t) →ₗ[k] ((Macro H i t →₀ k) ⧸ S)) :=
    { toFun:=fun x=>rightQuot21 (t:=t) W x
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        obtain ⟨v,rfl⟩ := (unitSpan W j t).mkQ_surjective z
        change S.mkQ (F (x+y) v)=S.mkQ (F x v)+S.mkQ (F y v)
        have read : F (x+y) v=F x v+F y v := congrArg (fun T=>T v) (map_add F x y)
        exact (congrArg S.mkQ read).trans (map_add S.mkQ _ _)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        obtain ⟨v,rfl⟩ := (unitSpan W j t).mkQ_surjective z
        change S.mkQ (F (c • x) v)=c • S.mkQ (F x v)
        have read : F (c • x) v=c • F x v := congrArg (fun T=>T v) (map_smul F c x)
        exact (congrArg S.mkQ read).trans (map_smul S.mkQ c _) }
  apply (unitSpan W i j).liftQ L
  intro x hx
  change L x=0
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := (unitSpan W j t).mkQ_surjective y
  change S.mkQ (F x v)=0
  exact (Submodule.Quotient.mk_eq_zero S).mpr (stableOnLeft21 W x hx v)

theorem actualOriginalQuotPaste_mk21 (W : Objectwise H g u m) {i j t : O}
    (x : Macro H i j →₀ k) (y : Macro H j t →₀ k) :
    actualOriginalQuotPaste21 W i j t ((unitSpan W i j).mkQ x) ((unitSpan W j t).mkQ y) =
      (unitSpan W i t).mkQ (actualPasteLinear21 k H i j t x y) := rfl

theorem actualOriginalQuotPaste_vertex_id21 (W : Objectwise H g u m) {i t : O}
    (x : (Macro H i t →₀ k) ⧸ unitSpan W i t) :
    actualOriginalQuotPaste21 W i i t (cls W (empty H i)) x=x ∧
    actualOriginalQuotPaste21 W i t t x (cls W (empty H t))=x := by
  let e:=originalCOSDegreeLabel21 g
  have one (s : O) : bareLinear k e s s (Finsupp.single (empty H s) 1)=1 :=
    (Finsupp.linearCombination_single (v:=fun P : Macro H s s => bareRead k e P) k 1 (empty H s)).trans
      (one_smul k (1:_))
  obtain ⟨z,rfl⟩ := (unitSpan W i t).mkQ_surjective x
  constructor
  · change (unitSpan W i t).mkQ (actualPasteLinear21 k H i i t (Finsupp.single (empty H i) 1) z) =
      (unitSpan W i t).mkQ z
    apply congrArg (unitSpan W i t).mkQ
    apply bareLinear_injective_at_fixed_Hom21 (H:=H) e i t
    rw [actualPasteLinear_bareRead21,one,one_mul]
  · change (unitSpan W i t).mkQ (actualPasteLinear21 k H i t t z (Finsupp.single (empty H t) 1)) =
      (unitSpan W i t).mkQ z
    apply congrArg (unitSpan W i t).mkQ
    apply bareLinear_injective_at_fixed_Hom21 (H:=H) e i t
    rw [actualPasteLinear_bareRead21,one,mul_one]

theorem actualOriginalQuotPaste_marked_unit21 (W : Objectwise H g u m) {i t : O}
    (x : (Macro H i t →₀ k) ⧸ unitSpan W i t) :
    actualOriginalQuotPaste21 W i i t (cls W (eta W i)) x=x ∧
    actualOriginalQuotPaste21 W i t t x (cls W (eta W t))=x := by
  simpa only [eta_is_local_empty] using actualOriginalQuotPaste_vertex_id21 W x

theorem actualOriginalQuotPaste_assoc21 (W : Objectwise H g u m) {i j s t : O}
    (x : (Macro H i j →₀ k) ⧸ unitSpan W i j) (y : (Macro H j s →₀ k) ⧸ unitSpan W j s)
    (z : (Macro H s t →₀ k) ⧸ unitSpan W s t) :
    actualOriginalQuotPaste21 W i s t (actualOriginalQuotPaste21 W i j s x y) z =
      actualOriginalQuotPaste21 W i j t x (actualOriginalQuotPaste21 W j s t y z) := by
  let e:=originalCOSDegreeLabel21 g
  obtain ⟨a,rfl⟩ := (unitSpan W i j).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (unitSpan W j s).mkQ_surjective y
  obtain ⟨c,rfl⟩ := (unitSpan W s t).mkQ_surjective z
  simp only [actualOriginalQuotPaste_mk21]
  apply congrArg (unitSpan W i t).mkQ
  apply bareLinear_injective_at_fixed_Hom21 (H:=H) e i t
  simp only [actualPasteLinear_bareRead21,mul_assoc]

#print axioms actualPasteLinear_bareRead21
#print axioms actualOriginalQuotPaste_mk21
#print axioms actualOriginalQuotPaste_vertex_id21
#print axioms actualOriginalQuotPaste_marked_unit21
#print axioms actualOriginalQuotPaste_assoc21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
