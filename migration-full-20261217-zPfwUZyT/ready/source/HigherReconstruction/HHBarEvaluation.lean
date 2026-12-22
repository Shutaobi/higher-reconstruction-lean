import HigherReconstruction.HHBarSquare

/-!
# §4 (4.2): evaluation in S and the normalized two-ended bar

For right R-modules S,T the normalized Hochschild cochains with
coefficient Homₖ(S,T) identify with maps S ⊗ B → T. We determine both
terms of the differential after this identification, including their
relative signs. No assumption that S or T is finite-dimensional is used.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open scoped TensorProduct

variable {k A B R S T : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

/-- Right actions in order of application: acting by ab means a and then b. -/
structure RightAct (k R S : Type*) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup S] [Module k S] where
  act : R →ₗ[k] S →ₗ[k] S
  one : ∀ s, act 1 s = s
  mul : ∀ a b s, act (a*b) s = act b (act a s)

variable (U : RightAct k R S) (W : RightAct k R T)

noncomputable def homActions : Actions k R (S →ₗ[k] T) where
  left := {
    toFun := fun a => LinearMap.lcomp k T (U.act a)
    map_add' := by
      intro a b
      ext h s
      change h (U.act (a+b) s) = h (U.act a s) + h (U.act b s)
      rw [map_add, LinearMap.add_apply, map_add]
    map_smul' := by
      intro r a
      ext h s
      change h (U.act (r • a) s) = r • h (U.act a s)
      rw [map_smul, LinearMap.smul_apply, map_smul]
  }
  right := {
    toFun := fun a => LinearMap.llcomp k S T T (W.act a)
    map_add' := by
      intro a b
      ext h s
      change W.act (a+b) (h s) = W.act a (h s) + W.act b (h s)
      rw [map_add, LinearMap.add_apply]
    map_smul' := by
      intro r a
      ext h s
      change W.act (r • a) (h s) = r • W.act a (h s)
      rw [map_smul, LinearMap.smul_apply]
  }
  oneLeft h := LinearMap.ext fun s => congrArg h (U.one s)
  oneRight h := LinearMap.ext fun s => W.one (h s)
  mulLeft a b h := LinearMap.ext fun s => congrArg h (U.mul a b s)
  mulRight a b h := LinearMap.ext fun s => W.mul a b (h s)
  commute _ _ _ := rfl

theorem homActions_apply (a b : R) (h : S →ₗ[k] T) (s : S) :
    (homActions U W).left a ((homActions U W).right b h) s =
      W.act b (h (U.act a s)) := rfl

abbrev Evaluated (k A S T : Type*) [Field k] [AddCommGroup S] [Module k S]
    [AddCommGroup T] [Module k T] := S ⊗[k] Words k A →ₗ[k] T

private noncomputable def swap :
    (Words k A →ₗ[k] S →ₗ[k] T) ≃ₗ[k] (S →ₗ[k] Words k A →ₗ[k] T) where
  toFun := LinearMap.flip
  invFun := LinearMap.flip
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def evaluate :
    (Words k A →ₗ[k] S →ₗ[k] T) ≃ₗ[k] Evaluated k A S T :=
  swap.trans (TensorProduct.lift.equiv k S (Words k A) T)

@[simp] theorem evaluate_apply (φ : Words k A →ₗ[k] S →ₗ[k] T) (s : S) (x : Words k A) :
    evaluate φ (s ⊗ₜ[k] x) = φ x s := rfl

@[simp] theorem evaluate_symm_apply (ψ : Evaluated k A S T) (x : Words k A) (s : S) :
    evaluate.symm ψ x s = ψ (s ⊗ₜ[k] x) := rfl

def barCochains (k S T : Type*) [Field k] [AddCommGroup S] [Module k S]
    [AddCommGroup T] [Module k T] (g : A → ℤ) (u : A) (p : ℤ) :
    Submodule k (Evaluated k A S T) where
  carrier := {ψ | ∀ s w, (u ∈ w ∨ degree g w ≠ -p) → ψ (s ⊗ₜ[k] word w) = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro φ ψ hp hq s w hw
    simp only [LinearMap.add_apply, hp s w hw, hq s w hw, add_zero]
  smul_mem' := by
    intro r φ hp s w hw
    simp only [LinearMap.smul_apply, hp s w hw, smul_zero]

theorem mem_bar {g : A → ℤ} {u : A} {p : ℤ} {ψ : Evaluated k A S T} :
    ψ ∈ barCochains k S T g u p ↔
    ∀ s w, (u ∈ w ∨ degree g w ≠ -p) → ψ (s ⊗ₜ[k] word w) = 0 := Iff.rfl

theorem evaluate_mem {g : A → ℤ} {u : A} {p : ℤ}
    {φ : Words k A →ₗ[k] S →ₗ[k] T} (hφ : φ ∈ cochains k (S →ₗ[k] T) g u p) :
    evaluate φ ∈ barCochains k S T g u p := by
  apply mem_bar.mpr
  intro s w hw
  rw [evaluate_apply,mem_cochains.mp hφ w hw,LinearMap.zero_apply]

theorem evaluate_symm_mem {g : A → ℤ} {u : A} {p : ℤ}
    {ψ : Evaluated k A S T} (hψ : ψ ∈ barCochains k S T g u p) :
    evaluate.symm ψ ∈ cochains k (S →ₗ[k] T) g u p :=
  mem_cochains.mpr fun w hw => LinearMap.ext fun s => mem_bar.mp hψ s w hw

noncomputable def evalIso (g : A → ℤ) (u : A) (p : ℤ) :
    cochains k (S →ₗ[k] T) g u p ≃ₗ[k] barCochains k S T g u p where
  toFun φ := ⟨evaluate φ.val, evaluate_mem φ.property⟩
  invFun ψ := ⟨evaluate.symm ψ.val, evaluate_symm_mem ψ.property⟩
  left_inv φ := Subtype.ext (evaluate.symm_apply_apply φ.val)
  right_inv ψ := Subtype.ext (evaluate.apply_symm_apply ψ.val)
  map_add' φ ψ := Subtype.ext (map_add evaluate φ.val ψ.val)
  map_smul' r φ := Subtype.ext (map_smul evaluate r φ.val)

variable (M : Model k A R)

noncomputable def barD (p : ℤ) :
    barCochains k S T M.g M.u p →ₗ[k] barCochains k S T M.g M.u (p+1) :=
  (evalIso M.g M.u (p+1)).toLinearMap.comp
    ((d M (homActions U W) p).comp (evalIso M.g M.u p).symm.toLinearMap)

theorem eval_d (p : ℤ) (φ : cochains k (S →ₗ[k] T) M.g M.u p) :
    barD U W M p (evalIso M.g M.u p φ) =
      evalIso M.g M.u (p+1) (d M (homActions U W) p φ) := by
  simp [barD]

theorem barD_sq (p : ℤ) (ψ : barCochains k S T M.g M.u p) :
    barD U W M (p+1) (barD U W M p ψ) = 0 := by
  obtain ⟨φ,rfl⟩ := (evalIso M.g M.u p).surjective ψ
  rw [eval_d,eval_d,d_sq,map_zero]

/-- Formula independent of the chosen implementation of currying.
The first entry acts on the input S, the final entry on the output T. -/
theorem barD_formula (p : ℤ) (ψ : barCochains k S T M.g M.u p) (s : S) (w : List A) :
    (barD U W M p ψ).val (s ⊗ₜ[k] word w) =
      ψ.val (s ⊗ₜ[k] M.b (word w)) +
      (match w with
       | [] => 0
       | a :: r => ψ.val ((U.act (M.proj (Finsupp.single a 1)) s) ⊗ₜ[k] word r)) -
      (match w.reverse with
       | [] => 0
       | a :: r => koszulSign k (degree M.g r.reverse) •
         W.act (M.proj (Finsupp.single a 1)) (ψ.val (s ⊗ₜ[k] word r.reverse))) := by
  let φ := evaluate.symm ψ.val
  let D := homActions U W
  have left : conv D.left M.τ φ (word w) s =
      match w with
       | [] => 0
       | a :: r => ψ.val ((U.act (M.proj (Finsupp.single a 1)) s) ⊗ₜ[k] word r) := by
    cases w with
    | nil => rw [conv_τ_left_nil]; rfl
    | cons a r => rw [conv_τ_left]; rfl
  have right : conv D.right.flip (φ.comp (parity M.g)) M.τ (word w) s =
      match w.reverse with
       | [] => 0
       | a :: r => koszulSign k (degree M.g r.reverse) •
         W.act (M.proj (Finsupp.single a 1)) (ψ.val (s ⊗ₜ[k] word r.reverse)) := by
    cases w using List.reverseRecOn with
    | nil => rw [conv_τ_right_nil]; rfl
    | append_singleton l a =>
      rw [right_term,List.reverse_concat]
      simp only [List.reverse_reverse]
      rfl
  change delta M D φ (word w) s = _
  rw [delta_eq,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.add_apply,
    left,right]
  rfl

theorem evaluate_pre (F : Words k A →ₗ[k] Words k B) (φ : Words k B →ₗ[k] S →ₗ[k] T) :
    evaluate (φ.comp F) = (evaluate φ).comp (TensorProduct.map LinearMap.id F) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro x
  change evaluate (φ.comp F) (s ⊗ₜ[k] x) =
    evaluate φ (TensorProduct.map LinearMap.id F (s ⊗ₜ[k] x))
  rw [TensorProduct.map_tmul]
  rfl

noncomputable def barPull {N : Model k B R} {f : List A → Letters k B}
    (gr : Graded M.g N.g f) (st : Strict M.u N.u f) (p : ℤ) :
    barCochains k S T N.g N.u p →ₗ[k] barCochains k S T M.g M.u p :=
  (evalIso M.g M.u p).toLinearMap.comp
    ((pull gr st p).comp (evalIso N.g N.u p).symm.toLinearMap)

theorem barPull_map (N : Model k B R) {f : List A → Letters k B}
    (gr : Graded M.g N.g f) (st : Strict M.u N.u f) (p : ℤ)
    (ψ : barCochains k S T N.g N.u p) :
    (barPull M (N:=N) gr st p ψ).val = ψ.val.comp (TensorProduct.map LinearMap.id (expand f)) := by
  change evaluate ((evaluate.symm ψ.val).comp (expand f)) = _
  rw [evaluate_pre,LinearEquiv.apply_symm_apply]

theorem barPull_chain (N : Model k B R) {f : List A → Letters k B}
    (gr : Graded M.g N.g f) (st : Strict M.u N.u f) (id0 : M.UnaryOnH0 N f)
    (amap : N.b.comp (expand f) = (expand f).comp M.b) (p : ℤ)
    (ψ : barCochains k S T N.g N.u p) :
    barD U W M p (barPull M (N:=N) gr st p ψ) =
      barPull M (N:=N) gr st (p+1) (barD U W N p ψ) := by
  obtain ⟨φ,rfl⟩ := (evalIso N.g N.u p).surjective ψ
  simp [barPull,barD,d_pull M (homActions U W) N gr st id0 amap]

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.barD_formula
#print axioms HigherReconstruction.HHBarMap.barPull_chain
