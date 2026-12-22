import HigherReconstruction.HHBarMap

/-!
# §4 (4.2): two-ended suspended bar operator

The two appearances of the quotient algebra R are linear maps out of the
word coalgebra. On positive lengths other than one they vanish.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open scoped TensorProduct

variable {k A B R V W X : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]

/-- The A∞ identity is the square-zero bar equation. A nonminimal source
is allowed: only the unit has prescribed unary differential. The projection
kills boundaries; only the binary operation must descend to the product. -/
structure Model (k A R : Type*) [Field k] [Ring R] [Algebra k R] where
  g : A → ℤ
  u : A
  m : List A → Letters k A
  proj : Letters k A →ₗ[k] R
  nonpos : ∀ a, g a ≤ -1
  grade : ∀ w, w ≠ [] → ∀ a ∈ (m w).support, g a = degree g w + 1
  unitGrade : g u = -1
  unitUnary : m [u] = 0
  unitLeft : ∀ a, m [u,a] = - Finsupp.single a 1
  unitRight : ∀ a, m [a,u] = koszulSign k (g a) • Finsupp.single a 1
  unitHigher : ∀ w, u ∈ w → 3 ≤ w.length → m w = 0
  projUnit : proj (Finsupp.single u 1) = 1
  projGrade : ∀ a, g a ≠ -1 → proj (Finsupp.single a 1) = 0
  projUnary : ∀ a, proj (m [a]) = 0
  projPair : ∀ a b, g a = -1 → g b = -1 →
    proj (m [a,b]) = -(proj (Finsupp.single a 1) * proj (Finsupp.single b 1))
  square : (insertionBar g m).comp (insertionBar g m) = 0

structure Actions (k R V : Type*) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] where
  left : R →ₗ[k] V →ₗ[k] V
  right : R →ₗ[k] V →ₗ[k] V
  oneLeft : ∀ x, left 1 x = x
  oneRight : ∀ x, right 1 x = x
  mulLeft : ∀ a b x, left (a*b) x = left a (left b x)
  mulRight : ∀ a b x, right (a*b) x = right b (right a x)
  commute : ∀ a b x, left a (right b x) = right b (left a x)

namespace Model
variable (M : Model k A R)

noncomputable def b : Words k A →ₗ[k] Words k A := insertionBar M.g M.m

noncomputable def τ : Words k A →ₗ[k] R := M.proj.comp corestrict

theorem τ_word (w : List A) :
    M.τ (word w) = match w with | [a] => M.proj (Finsupp.single a 1) | _ => 0 := by
  rw [τ, LinearMap.comp_apply, corestrict_word]
  match w with
  | [] => exact map_zero _
  | [_] => rfl
  | _ :: _ :: _ => exact map_zero _

theorem proj_kill (x : Letters k A) (h : ∀ a ∈ x.support, M.g a ≠ -1) : M.proj x = 0 := by
  have w : x = x.sum (fun a r => r • Finsupp.single a 1) := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [w, map_finsuppSum, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [map_smul, M.projGrade a (h a ha), smul_zero]

theorem τ_parity : M.τ.comp (parity M.g) = -M.τ := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, parity_word, map_smul, LinearMap.neg_apply, τ_word]
  match w with
  | [] => simp
  | [a] =>
    by_cases ha : M.g a = -1
    · simp [degree, ha, koszulSign]
    · simp [M.projGrade a ha]
  | _ :: _ :: _ => simp

theorem proj_higher (N : Model k B R) {f : List A → Letters k B} (gr : Graded M.g N.g f)
    (w : List A) (hw : 2 ≤ w.length) : N.proj (f w) = 0 := by
  apply N.proj_kill
  intro a ha
  have d := gr w (by intro h; simp [h] at hw) a ha
  have bound := degree_le_length M.g M.nonpos w
  omega

def UnaryOnH0 (N : Model k B R) (f : List A → Letters k B) : Prop :=
  ∀ a, M.g a = -1 → N.proj (f [a]) = M.proj (Finsupp.single a 1)

theorem τ_expand (N : Model k B R) {f : List A → Letters k B} (gr : Graded M.g N.g f)
    (id0 : M.UnaryOnH0 N f) : N.τ.comp (expand f) = M.τ := by
  rw [τ, LinearMap.comp_assoc, corestrict_expand]
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, taylor_word, τ_word]
  match w with
  | [] => exact map_zero _
  | [a] =>
    by_cases ha : M.g a = -1
    · exact id0 a ha
    · change N.proj (f [a]) = M.proj (Finsupp.single a 1)
      rw [M.projGrade a ha]
      apply N.proj_kill
      intro b hb
      rw [gr [a] (by simp) b hb]
      simpa [degree]
  | a :: c :: r => exact M.proj_higher N gr _ (by simp)

end Model

noncomputable def conv (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) : Words k A →ₗ[k] X :=
  (TensorProduct.lift μ).comp ((TensorProduct.map φ ψ).comp deconcat)

theorem conv_word (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) (w : List A) :
    conv μ φ ψ (word w) =
      ((splits w).map fun z => μ (φ (word z.1)) (ψ (word z.2))).sum := by
  simp only [conv, LinearMap.comp_apply, deconcat_word, map_list_sum, List.map_map,
    Function.comp_def, TensorProduct.map_tmul, TensorProduct.lift.tmul]

theorem conv_pre (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k B →ₗ[k] V) (ψ : Words k B →ₗ[k] W)
    {F : Words k A →ₗ[k] Words k B} (coal : Coal F) :
    (conv μ φ ψ).comp F = conv μ (φ.comp F) (ψ.comp F) := by
  unfold conv
  unfold Coal at coal
  simp only [TensorProduct.map_comp, LinearMap.comp_assoc, coal]

theorem conv_add₁ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ φ' : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) :
    conv μ (φ + φ') ψ = conv μ φ ψ + conv μ φ' ψ := by
  apply ext_word
  intro w
  simp only [LinearMap.add_apply, conv_word, map_add, List.sum_map_add]

theorem conv_add₂ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ ψ' : Words k A →ₗ[k] W) :
    conv μ φ (ψ + ψ') = conv μ φ ψ + conv μ φ ψ' := by
  apply ext_word
  intro w
  simp only [LinearMap.add_apply, conv_word, map_add, List.sum_map_add]

private theorem sum_smul {I : Type*} (l : List I) (u : I → X) (r : k) :
    (l.map (fun i => r • u i)).sum = r • (l.map u).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, smul_add]

theorem conv_smul₁ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) (r : k) :
    conv μ (r • φ) ψ = r • conv μ φ ψ := by
  apply ext_word
  intro w
  simp only [LinearMap.smul_apply, conv_word, map_smul, sum_smul]

theorem conv_smul₂ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) (r : k) :
    conv μ φ (r • ψ) = r • conv μ φ ψ := by
  apply ext_word
  intro w
  simp only [LinearMap.smul_apply, conv_word, map_smul, sum_smul]

/-- dφ(x) = φ(bx) + Σ τ(x₁)·φ(x₂) - Σ (-1)^|x₁| φ(x₁)·τ(x₂). -/
noncomputable def delta (M : Model k A R) (D : Actions k R V) :
    (Words k A →ₗ[k] V) →ₗ[k] (Words k A →ₗ[k] V) where
  toFun φ := φ.comp M.b + conv D.left M.τ φ - conv D.right.flip (φ.comp (parity M.g)) M.τ
  map_add' φ ψ := by
    simp only [LinearMap.add_comp, conv_add₁, conv_add₂]
    abel
  map_smul' r φ := by
    simp only [RingHom.id_apply, LinearMap.smul_comp, conv_smul₁, conv_smul₂, smul_add, smul_sub]

theorem delta_eq (M : Model k A R) (D : Actions k R V) (φ : Words k A →ₗ[k] V) :
    delta M D φ =
      φ.comp M.b + conv D.left M.τ φ - conv D.right.flip (φ.comp (parity M.g)) M.τ := rfl

theorem delta_pull (M : Model k A R) (N : Model k B R) (D : Actions k R V)
    {f : List A → Letters k B} (gr : Graded M.g N.g f) (id0 : M.UnaryOnH0 N f)
    (amap : N.b.comp (expand f) = (expand f).comp M.b) (φ : Words k B →ₗ[k] V) :
    delta M D (φ.comp (expand f)) = (delta N D φ).comp (expand f) := by
  have cf : Coal (expand f) := expand_is_coalgebra f
  rw [delta_eq, delta_eq, LinearMap.sub_comp, LinearMap.add_comp,
    conv_pre _ _ _ cf, conv_pre _ _ _ cf, M.τ_expand N gr id0,
    LinearMap.comp_assoc (expand f) N.b, amap, LinearMap.comp_assoc (expand f) (parity N.g),
    parity_expand gr, LinearMap.comp_assoc M.b, LinearMap.comp_assoc (parity M.g)]

end HigherReconstruction.HHBarMap
