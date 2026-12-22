import HigherReconstruction.PaperJoins.Sec025COSDJCearlyAfterFormalB
import HigherReconstruction.PaperJoins.Sec025COSDJWholeLeftMarkedBlock
import HigherReconstruction.PaperJoins.Sec025COSBareLinearFixedHomInjective
import HigherReconstruction.PaperJoins.Sec025COSDJActualRangeComplete
import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! ## Component 03: ctxRule21 -/
/-! Add after the genuine colored quotient core, with
HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo and
HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21 imported.
This exact product rule is for a vertex unit in genuinely typed contexts. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem raw_single_mark21 {J : ℤ → Type} (M : Ops k (Sigma J)) (z : Sigma J)
    (un : M [z] = 0) (gr : susp J z = -1) :
    rawCobDifferential21 M (bareCobOneBlock21 k [z]) = 0 ∧
      rawCobParity21 k J (bareCobOneBlock21 k [z]) = bareCobOneBlock21 k [z] := by
  have rep : bareCobOneBlock21 k [z] = bareBlock21 k ⟨[z],by simp⟩ := by
    simp [bareCobOneBlock21]
  have nin : bareCobOneBlock21 k ([] : List (Sigma J)) = 0 := by simp [bareCobOneBlock21]
  have ins : insertionBar (susp J) M (word [z]) = 0 := by
    have sites : insertionSites [z] = [([],[z],[])] := rfl
    rw [insertionBar_word,sites]
    change koszulSign k (degree (susp J) []) • (word [] * letter (M [z]) * word []) + 0 = 0
    rw [un,map_zero,mul_zero,zero_mul,smul_zero,add_zero]
  constructor
  · rw [rep,rawCobDifferential_block21]
    change bareCobBlockDifferential21 M [z] = 0
    have lr : splits [z] = [([],[z]),([z],[])] := rfl
    rw [bareCobBlockDifferential21,ins,map_zero,lr]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bareCobSplit21,nin,
      zero_mul,mul_zero,smul_zero,add_zero,sub_self]
  · rw [rep,rawCobParity_block21]
    have d : degree (susp J) [z] + 1 = 0 := by
      change (susp J z + 0) + 1 = 0
      omega
    rw [d]
    have sign0 : koszulSign k (0 : ℤ) = 1 := by norm_num [koszulSign]
    rw [sign0,one_smul]

theorem actual_dJ_local_unit_context_rule21 (W : Objectwise H g u m) {i j l : O}
    (P : Macro H i j) (T : Macro H j l) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let X := bareRead k e P
    let U := bareCobOneBlock21 k [e (u j)]
    let Y := bareRead k e T
    let d := rawCobDifferential21 M
    let s := rawCobParity21 k J
    d (bareRead k e (paste (paste P (eta W j)) T) - bareRead k e (paste P T)) =
      (d X * U * Y - d X * Y) + (s X * U * d Y - s X * d Y) := by
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let z := e (u j)
  let X := bareRead k e P
  let U := bareCobOneBlock21 k [z]
  let Y := bareRead k e T
  have un : M [z] = 0 := by
    change Finsupp.mapDomain e (m [u j]) = 0
    rw [W.minimal.unary,Finsupp.mapDomain_zero]
  have gr : susp J z = -1 := by
    change g (u j) + 1 - 1 = -1
    have hz := W.unit_degree j
    omega
  obtain ⟨du,su⟩ := raw_single_mark21 M z un gr
  have re : bareRead k e (eta W j) = U := mul_one _
  change rawCobDifferential21 M (bareRead k e (paste (paste P (eta W j)) T) -
      bareRead k e (paste P T)) =
    (rawCobDifferential21 M X * U * Y - rawCobDifferential21 M X * Y) +
      (rawCobParity21 k J X * U * rawCobDifferential21 M Y -
        rawCobParity21 k J X * rawCobDifferential21 M Y)
  rw [map_sub,bareRead_paste,bareRead_paste,bareRead_paste,re]
  change rawCobDifferential21 M (X*U*Y) - rawCobDifferential21 M (X*Y) = _
  change rawCobDifferential21 M U = 0 at du
  change rawCobParity21 k J U = U at su
  simp only [rawCobDifferential_leibniz21 M,map_mul,du,su,mul_zero,add_zero]
  abel

#print axioms actual_dJ_local_unit_context_rule21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 07: fixedDTrue -/
/-! Suffix after the actual fixed-Hom injectivity and all-word
preservation proofs. No assumed closure of the ideal, no anonymous
differential from a different target, and no globally distinguished unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift

theorem originalHomDifferential_and_ideal_test21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) (i l : O) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let B := bareLinear (H:=H) k e i l
    let d := rawCobDifferential21 M
    ∃! D : (Macro H i l →₀ k) →ₗ[k] (Macro H i l →₀ k),
      (∀ z, B (D z)=d (B z)) ∧
      (∀ z, D z ∈ unitSpan W i l ↔ d (B z) ∈ (unitSpan W i l).map B) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let B := bareLinear (H:=H) k e i l
  let d := rawCobDifferential21 M
  let E := Macro H i l →₀ k
  have inj : Function.Injective B := bareLinear_injective_at_fixed_Hom21 (H:=H) e i l
  have pre (x : E) : ∃ y : E, B y = d (B x) := actual_d_preserves_originalHom21 W i l x
  let D : E →ₗ[k] E :=
    { toFun := fun x => (pre x).choose
      map_add' := by
        intro x y
        apply inj
        calc
          B ((pre (x+y)).choose) = d (B (x+y)) := (pre (x+y)).choose_spec
          _ = d (B x) + d (B y) := by rw [B.map_add, d.map_add]
          _ = B (pre x).choose + B (pre y).choose :=
            congrArg₂ (· + ·) (pre x).choose_spec.symm (pre y).choose_spec.symm
          _ = B ((pre x).choose + (pre y).choose) := (B.map_add _ _).symm
      map_smul' := by
        intro c x
        apply inj
        change B ((pre (c • x)).choose) = B (c • (pre x).choose)
        calc
          B ((pre (c • x)).choose) = d (B (c • x)) := (pre (c • x)).choose_spec
          _ = c • d (B x) := by rw [B.map_smul, d.map_smul]
          _ = c • B (pre x).choose := congrArg (fun t => c • t) (pre x).choose_spec.symm
          _ = B (c • (pre x).choose) := (B.map_smul _ _).symm }
  have rd (z : E) : B (D z) = d (B z) := (pre z).choose_spec
  change ∃! F : E →ₗ[k] E, (∀ z, B (F z)=d (B z)) ∧
    (∀ z, F z ∈ unitSpan W i l ↔ d (B z) ∈ (unitSpan W i l).map B)
  refine ⟨D,⟨rd,?_⟩,?_⟩
  · intro z
    constructor
    · intro hz
      exact ⟨D z,hz,rd z⟩
    · rintro ⟨y,hy,he⟩
      have h : y = D z := inj (he.trans (rd z).symm)
      exact h ▸ hy
  · intro F hf
    apply LinearMap.ext
    intro z
    exact inj ((hf.1 z).trans (rd z).symm)

#print axioms originalHomDifferential_and_ideal_test21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 19: allUnitsD -/
/-! Suffix after actual_dJ_local_unit_context_rule21, and
actual_d_preserves_originalHom21 (with RawCobarDerivation21 in scope).
This verifies the entire Rel.unit family, not an extra premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem unitBasisCoefficient21 {J : ℤ → Type} (e : A → Sigma J) {i j : O}
    (P : Macro H i j) (c : k) : bareLinear k e i j (Finsupp.single P c) = c • bareRead k e P :=
  Finsupp.linearCombination_single (v:=fun q : Macro H i j => bareRead k e q) k c P

private theorem unitalLinear21 {C E : Type} [AddCommMonoid E] [Module k E]
    (F : (C →₀ k) →ₗ[k] E) (S : Submodule k E) (v : C →₀ k)
    (h : ∀ a, F (Finsupp.single a 1) ∈ S) : F v ∈ S := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | single a c =>
    have eq : Finsupp.single a c = c • Finsupp.single a (1:k) := by
      rw [Finsupp.smul_single']
      change Finsupp.single a c = Finsupp.single a (c*1)
      rw [mul_one]
    rw [eq,map_smul]
    exact S.smul_mem _ (h a)

private theorem arbitraryUnitRanges21 (W : Objectwise H g u m) {J : ℤ → Type}
    (e : A → Sigma J) {i j l : O} {x y : RawBlockAlgebra21 k J}
    (hx : x ∈ LinearMap.range (bareLinear (H:=H) k e i j))
    (hy : y ∈ LinearMap.range (bareLinear (H:=H) k e j l)) :
    x * bareCobOneBlock21 k [e (u j)] * y - x * y ∈
      (unitSpan W i l).map (bareLinear (H:=H) k e i l) := by
  let S := (unitSpan W i l).map (bareLinear (H:=H) k e i l)
  let U := bareCobOneBlock21 k [e (u j)]
  let rx (x : RawBlockAlgebra21 k J) : RawBlockAlgebra21 k J →ₗ[k] RawBlockAlgebra21 k J :=
    { toFun := fun y => x*U*y-x*y
      map_add' := by intro y z; simp only [mul_add]; abel
      map_smul' := by intro c y; change x*U*(c • y)-x*(c • y)=c • (x*U*y-x*y)
                      simp only [mul_smul_comm,smul_sub] }
  let ly (y : RawBlockAlgebra21 k J) : RawBlockAlgebra21 k J →ₗ[k] RawBlockAlgebra21 k J :=
    { toFun := fun x => x*U*y-x*y
      map_add' := by intro x z; simp only [add_mul]; abel
      map_smul' := by intro c x; change (c • x)*U*y-(c • x)*y=c • (x*U*y-x*y)
                      simp only [smul_mul_assoc,smul_sub] }
  have basis (P : Macro H i j) (T : Macro H j l) : (rx (bareRead k e P)) (bareRead k e T) ∈ S := by
    refine ⟨Finsupp.single (paste (paste P (eta W j)) T) 1-Finsupp.single (paste P T) 1,
      Submodule.subset_span (Rel.unit (W:=W) j P T),?_⟩
    have hu : bareRead k e (eta W j) = U := mul_one _
    change bareLinear k e i l _ = bareRead k e P*U*bareRead k e T-bareRead k e P*bareRead k e T
    simp only [map_sub,unitBasisCoefficient21,one_smul,bareRead_paste,hu]
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  have right (P : Macro H i j) :
      (rx (bareRead k e P)) (bareLinear k e j l w) ∈ S := by
    apply unitalLinear21 ((rx (bareRead k e P)).comp (bareLinear (H:=H) k e j l)) S w
    intro T
    change (rx (bareRead k e P)) (bareLinear k e j l (Finsupp.single T 1)) ∈ S
    rw [unitBasisCoefficient21,one_smul]
    exact basis P T
  apply unitalLinear21 ((ly (bareLinear k e j l w)).comp (bareLinear (H:=H) k e i j)) S v
  intro P
  change (ly (bareLinear k e j l w)) (bareLinear k e i j (Finsupp.single P 1)) ∈ S
  rw [unitBasisCoefficient21,one_smul]
  exact right P

theorem parityMacroRange21 {J : ℤ → Type} (e : A ≃ Sigma J) {i j : O} (P : Macro H i j) :
    rawCobParity21 k J (bareRead k e P) ∈ LinearMap.range (bareLinear (H:=H) k e i j) := by
  let B := bareCobOneBlock21 k (J:=J)
  have sc (bs : List (List A)) (nz : ∀ b ∈ bs, b ≠ []) :
      ∃ c : k, rawCobParity21 k J ((bs.map (fun b => B (b.map e))).prod) =
        c • (bs.map (fun b => B (b.map e))).prod := by
    induction bs with
    | nil => exact ⟨1,(map_one _).trans (one_smul _ _).symm⟩
    | cons b bs ih =>
      have ne : b ≠ [] := nz b (by simp)
      have nb : b.map e ≠ [] := by simpa using ne
      have rep : B (b.map e)=bareBlock21 k ⟨b.map e,nb⟩ := by simp [B,bareCobOneBlock21,nb]
      have base : rawCobParity21 k J (B (b.map e)) =
          koszulSign k (degree (susp J) (b.map e)+1) • B (b.map e) := by
        rw [rep]
        exact rawCobParity_block21 _
      obtain ⟨c,hc⟩ := ih (fun p hp => nz p (List.mem_cons_of_mem _ hp))
      refine ⟨koszulSign k (degree (susp J) (b.map e)+1)*c,?_⟩
      change rawCobParity21 k J (B (b.map e)*(bs.map (fun z => B (z.map e))).prod) = _
      rw [map_mul,base,hc,smul_mul_assoc,mul_smul_comm,smul_smul]
      rfl
  obtain ⟨c,hc⟩ := sc P.val P.property.1
  exact ⟨Finsupp.single P c,(unitBasisCoefficient21 e P c).trans hc.symm⟩

theorem actual_dJ_all_contextual_units21 (W : Objectwise H g u m) {i j l : O}
    (P : Macro H i j) (T : Macro H j l) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    let B := bareLinear (H:=H) k e i l
    rawCobDifferential21 M (B (Finsupp.single (paste (paste P (eta W j)) T) 1 -
      Finsupp.single (paste P T) 1)) ∈ (unitSpan W i l).map B := by
  classical
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let U := bareCobOneBlock21 k [e (u j)]
  let d := rawCobDifferential21 M
  let σ := rawCobParity21 k J
  let X := bareRead k e P
  let Y := bareRead k e T
  let S := (unitSpan W i l).map (bareLinear (H:=H) k e i l)
  have read (p q : O) (Z : Macro H p q) :
      bareLinear k e p q (Finsupp.single Z 1) = bareRead k e Z := (unitBasisCoefficient21 e Z 1).trans (one_smul _ _)
  have dx := actual_d_preserves_originalHom21 W i j (Finsupp.single P 1)
  change d (bareLinear k e i j (Finsupp.single P 1)) ∈ _ at dx
  rw [read] at dx
  have dy := actual_d_preserves_originalHom21 W j l (Finsupp.single T 1)
  change d (bareLinear k e j l (Finsupp.single T 1)) ∈ _ at dy
  rw [read] at dy
  have y : Y ∈ LinearMap.range (bareLinear (H:=H) k e j l) := ⟨Finsupp.single T 1,read _ _ T⟩
  have lr := actual_dJ_local_unit_context_rule21 W P T
  change d (bareRead k e (paste (paste P (eta W j)) T)-bareRead k e (paste P T)) =
    (d X*U*Y-d X*Y) + (σ X*U*d Y-σ X*d Y) at lr
  change d (bareLinear k e i l _) ∈ S
  rw [map_sub,read,read,lr]
  exact S.add_mem (arbitraryUnitRanges21 W e dx y)
    (arbitraryUnitRanges21 W e (parityMacroRange21 e P) dy)

#print axioms actual_dJ_all_contextual_units21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 20: dJFinal -/
/-! Final ideal closure and the descended ungraded linear differential
on this particular Hom quotient. Actual full-block, source-range and
unit-context results are theorems used here, not hypotheses. We do not
infer any claimed quasi-equivalence or a grading comparison from this. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem atomCoeffImage21 {J : ℤ → Type} (e : A → Sigma J) {i j : O} (X : Macro H i j) (c : k) :
    bareLinear k e i j (Finsupp.single X c) = c • bareRead k e X :=
  Finsupp.linearCombination_single (v:=fun p : Macro H i j => bareRead k e p) k c X

theorem actual_range_context_preserves_span21 (W : Objectwise H g u m) {J : ℤ → Type}
    (e : A → Sigma J) {i j s t : O} {x z y : RawBlockAlgebra21 k J}
    (hx : x ∈ LinearMap.range (bareLinear (H:=H) k e i j))
    (hz : z ∈ (unitSpan W j s).map (bareLinear k e j s))
    (hy : y ∈ LinearMap.range (bareLinear (H:=H) k e s t)) :
    x*z*y ∈ (unitSpan W i t).map (bareLinear k e i t) := by
  let S := (unitSpan W i t).map (bareLinear k e i t)
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  have left (P : Macro H i j) (v : Macro H s t →₀ k) :
      bareRead k e P*z*bareLinear k e s t v ∈ S := by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero,mul_zero]; exact S.zero_mem
    | add v w hv hw => rw [map_add,mul_add]; exact S.add_mem hv hw
    | single T c =>
      rw [atomCoeffImage21,mul_smul_comm]
      exact S.smul_mem _ (actual_raw_context_preserves_span21 W e P T hz)
  change bareLinear k e i j p*z*bareLinear k e s t q∈S
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero,zero_mul,zero_mul]; exact S.zero_mem
  | add f h hf hh => rw [map_add,add_mul,add_mul]; exact S.add_mem hf hh
  | single P c =>
    rw [atomCoeffImage21,smul_mul_assoc,smul_mul_assoc]
    exact S.smul_mem _ (left P q)

theorem actual_dJ_all_contextual_marked21 (W : Objectwise H g u m) {i j s t v : O}
    (P : Macro H i j) (T : Macro H s t) (w : List A) (hw : H.Path j s w)
    (ne : w≠[]) (big : 2≤w.length) (hit : u v∈w) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun s => Finsupp.mapDomain e (m (s.map e.symm))
    let B := bareLinear (H:=H) k e i t
    rawCobDifferential21 M (B (Finsupp.single (paste (paste P (block w hw ne)) T) 1))∈
      (unitSpan W i t).map B := by
  classical
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun l => Finsupp.mapDomain e (m (l.map e.symm))
  let d := rawCobDifferential21 M
  let σ := rawCobParity21 k J
  let Z := block w hw ne
  let x := bareRead k e P
  let z := bareRead k e Z
  let y := bareRead k e T
  let S := (unitSpan W i t).map (bareLinear k e i t)
  let S₀ := (unitSpan W j s).map (bareLinear k e j s)
  have read {a b : O} (X : Macro H a b) : bareLinear k e a b (Finsupp.single X 1) = bareRead k e X :=
    (atomCoeffImage21 e X 1).trans (one_smul _ _)
  have xr := actual_d_preserves_originalHom21 W i j (Finsupp.single P 1)
  have yr := actual_d_preserves_originalHom21 W s t (Finsupp.single T 1)
  change d (bareLinear k e i j (Finsupp.single P 1)) ∈ _ at xr
  change d (bareLinear k e s t (Finsupp.single T 1)) ∈ _ at yr
  rw [read] at xr yr
  have ry : y ∈ LinearMap.range (bareLinear (H:=H) k e s t) := ⟨Finsupp.single T 1,read T⟩
  have px := parityMacroRange21 (k:=k) e P
  have iz : z∈S₀ := by
    have rid : paste (paste (empty H j) Z) (empty H s) = Z := Subtype.ext (List.append_nil Z.val)
    have hb : Finsupp.single (paste (paste (empty H j) Z) (empty H s)) (1:k)∈unitSpan W j s :=
      Submodule.subset_span (Rel.marked (W:=W) j s (empty H j) (empty H s) w hw ne big v hit)
    rw [rid] at hb
    exact ⟨Finsupp.single Z 1,hb,read Z⟩
  have repB : z=bareCobOneBlock21 k (w.map e) := mul_one _
  have dz : d z∈S₀ := by rw [repB]; exact actual_dJ_all_marked_blocks21 W hw big hit
  have pz : σ z∈S₀ := by
    have hne : w.map e≠[] := by simpa using ne
    have rep : z=bareBlock21 k ⟨w.map e,hne⟩ := repB.trans (by simp [bareCobOneBlock21,hne])
    have h : σ z=koszulSign k (degree (susp J) (w.map e)+1) • z := by
      rw [rep]
      exact rawCobParity_block21 _
    rw [h]
    exact S₀.smul_mem _ iz
  have a₁ := actual_range_context_preserves_span21 W e xr iz ry
  have a₂ := actual_range_context_preserves_span21 W e px dz ry
  have a₃ := actual_range_context_preserves_span21 W e px pz yr
  change d (bareLinear k e i t (Finsupp.single (paste (paste P Z) T) 1))∈S
  rw [read,bareRead_paste,bareRead_paste]
  change rawCobDifferential21 M (x*z*y)∈S
  rw [rawCobDifferential_leibniz21,rawCobDifferential_leibniz21,map_mul,add_mul]
  exact S.add_mem (S.add_mem a₁ a₂) a₃

/-- Both original families hold in all colors and at every word length. -/
theorem actual_dJ_all_relations21 (W : Objectwise H g u m) (i t : O)
    (z : Macro H i t →₀ k) (hz : z∈unitSpan W i t) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun l => Finsupp.mapDomain e (m (l.map e.symm))
    let B := bareLinear (H:=H) k e i t
    rawCobDifferential21 M (B z)∈(unitSpan W i t).map B := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun l => Finsupp.mapDomain e (m (l.map e.symm))
  let B := bareLinear (H:=H) k e i t
  let S := (unitSpan W i t).map B
  let F := (rawCobDifferential21 M).comp B
  have sub : unitSpan W i t ≤ S.comap F := by
    apply Submodule.span_le.mpr
    intro r hr
    change Rel W i t r at hr
    change F r∈S
    cases hr with
    | unit j P T => exact actual_dJ_all_contextual_units21 W P T
    | marked j s P T w path ne big v hit => exact actual_dJ_all_contextual_marked21 W P T w path ne big hit
  exact sub hz

theorem actual_originalUnitSpan_differential_descends21 (W : Objectwise H g u m) (i t : O) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun l => Finsupp.mapDomain e (m (l.map e.symm))
    let B := bareLinear (H:=H) k e i t
    let E := Macro H i t →₀ k
    let K := unitSpan W i t
    ∃ D : E →ₗ[k] E, (∀ z, B (D z)=rawCobDifferential21 M (B z)) ∧
      (∀ z∈K, D z∈K) ∧
      ∃! q : (E⧸K) →ₗ[k] (E⧸K), ∀ z : E, q (K.mkQ z)=K.mkQ (D z) := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun l => Finsupp.mapDomain e (m (l.map e.symm))
  let B := bareLinear (H:=H) k e i t
  let E := Macro H i t →₀ k
  let K := unitSpan W i t
  obtain ⟨D,hd,_⟩ := originalHomDifferential_and_ideal_test21 W i t
  have stable (z : E) (hz : z∈K) : D z∈K := (hd.2 z).mpr (actual_dJ_all_relations21 W i t z hz)
  have ker : K ≤ LinearMap.ker (K.mkQ.comp D) := by
    intro z hz
    exact (Submodule.Quotient.mk_eq_zero K).mpr (stable z hz)
  let q := K.liftQ (K.mkQ.comp D) ker
  refine ⟨D,hd.1,stable,q,?_,?_⟩
  · intro z
    rfl
  · intro q' hh
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := K.mkQ_surjective z
    exact hh v

#print axioms actual_dJ_all_contextual_marked21
#print axioms actual_dJ_all_relations21
#print axioms actual_originalUnitSpan_differential_descends21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
