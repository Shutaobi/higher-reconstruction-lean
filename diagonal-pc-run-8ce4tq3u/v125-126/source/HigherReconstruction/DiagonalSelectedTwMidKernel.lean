import HigherReconstruction.DiagonalSelectedTwMidFlags
import HigherReconstruction.OddRoofBrace
import HigherReconstruction.HHBarSquare
import HigherReconstruction.HHBarUnfoldDetect

/-! The charge involution acts on the whole cofree coalgebra, including
negative powers of q. A fixed Taylor operation therefore commutes with
it after signed extension, not just on primitive letters. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Midpoint
open BarTriangular BarCoderivation BarMarked BarVariation BarDesuspension
open HHBarMap Characteristic.Unfold ContactFormal.BarLog ContactFormal.BarLog.Middle
open scoped TensorProduct
variable {k A : Type*} [Field k] {e : A → ℕ} {g c : A → ℤ}
  {F G : Module.End k (Words k A)}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500


theorem read_expands (a : Coal F) (b : F 1 = 1) :
    expand (Characteristic.read F) = F := by
  apply coal_eq (expand_is_coalgebra _) a (expand_empty _) b
  intro w
  rw [← LinearMap.comp_apply,corestrict_expand,taylor_word]
  cases w with
  | nil => rw [word_nil,b,← word_nil,corestrict_word]
  | cons => rfl

theorem reflected (c : A → ℤ) :
    parity (k:=k) c * parity c = (1 : Module.End k (Words k A)) :=
  HHBarMap.parity_sq c

theorem coordinate (c : A → ℤ) (x : Words k A) :
    corestrict (parity c x) = push id c (corestrict x) := by
  have eq : corestrict.comp (parity (k:=k) c) = (push id c).comp corestrict := by
    apply HHBarMap.ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,parity_word,map_smul,corestrict_word]
    match w with
    | [] => simp
    | [a] => simp [push_single,degree,Finsupp.smul_single]
    | _::_::_ => simp
  exact LinearMap.congr_fun eq x

theorem diagonal (c : A → ℤ) (P : List A → Prop)
    (x : Words k A) (a : x ∈ Supported k P) : parity c x ∈ Supported k P := by
  apply (Finsupp.mem_supported k _).mpr
  intro w hw
  apply (Finsupp.mem_supported k _).mp a
  apply Finsupp.mem_support_iff.mpr
  intro h
  have e : coeff (FreeMonoid.toList w) x = 0 := h
  have z : coeff (FreeMonoid.toList w) (parity c x) = 0 := by
    rw [coeff_parity,e,smul_zero]
  exact Finsupp.mem_support_iff.mp hw z

theorem conjugate_flag (c : A → ℤ) (a : Triangular (F-1) e) :
    Triangular (parity c * F * parity c - 1) e := by
  have eq : parity c * F * parity c - 1 = parity c * (F-1) * parity c := by
    rw [mul_sub,mul_one,sub_mul,reflected]
  rw [eq]
  intro u v nz
  apply a u v
  intro h
  have hv : coeff u ((F-1) (word v)) = 0 := h
  apply nz
  change coeff u (parity c ((F-1) (parity c (word v)))) = 0
  rw [coeff_parity,parity_word,map_smul,map_smul,hv,smul_zero,smul_zero]

theorem parity_grade_at (c g : A → ℤ) :
    Graded g g (Characteristic.read (parity (k:=k) c)) := by
  intro w _
  apply grade_core
  rw [parity_word]
  exact Submodule.smul_mem _ _ (word_grade g w)

/-- Equality in the same signed coordinates as fixed_iff; the caller
uses c = chargeQ on the actual Laurent letters. -/
theorem read_invariant {T : Module.End k (Words k A)}
    (a : T * parity c = parity c * T) :
    ∀ w, push id c (Characteristic.read T w) =
      koszulSign k (degree c w) • Characteristic.read T w := by
  intro w
  have e : T (parity c (word w)) = parity c (T (word w)) :=
    LinearMap.congr_fun a _
  rw [Characteristic.read,← coordinate,← e,parity_word,map_smul,map_smul]

theorem insertion_fixed (g : A → ℤ) {U : Co k A}
    (h : ∀ w, push id c (U w) = koszulSign k (degree c w) • U w) :
    insertionBar g U * parity c = parity c * insertionBar g U := by
  have co := read_expands (parity_coal (k:=k) c) (parity_one _)
  have d := insertion_odd (k:=k) g U
  have crit := corestrict_defect_iff _ g g (parity_grade_at (k:=k) c g) d d
  rw [co] at crit
  apply crit.mp
  apply HHBarMap.ext_word
  intro w
  rw [defect,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,map_sub,coordinate,parity_word,map_smul,map_smul,
    ← LinearMap.comp_apply corestrict (insertionBar g U),
    BarNormalizedDefect.corestrict_insertion,taylor_word,LinearMap.zero_apply]
  cases w with
  | nil => simp
  | cons a w => exact sub_eq_zero.mpr ((h (a::w)).symm)

#print axioms read_expands
#print axioms conjugate_flag
#print axioms read_invariant
#print axioms insertion_fixed
end HigherReconstruction.OddRoof.Taylor.Midpoint
end

/-! Strictness, the suspended grading and the isolated unit are encoded
as linear conditions on the actual coalgebra map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Midpoint
open BarTriangular BarCoderivation BarMarked BarVariation BarDesuspension
open HHBarMap Characteristic.Unfold ContactFormal.BarLog ContactFormal.BarLog.Middle
open scoped TensorProduct
variable {k A : Type*} [Field k] {e : A → ℕ} {g c : A → ℤ}
  {F G : Module.End k (Words k A)}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500


structure Shape (g : A → ℤ) (u : A) (G : Module.End k (Words k A)) : Prop where
  coal : Coal G
  empty : G 1 = 1
  unit : G (word [u]) = word [u]
  deg : ∀ n x, x ∈ Homogeneous k g n → G x ∈ Homogeneous k g n
  norm : ∀ x, x ∈ Degenerate k u → G x ∈ Degenerate k u

variable {u : A}

theorem Shape.mul (a : Shape g u F) (b : Shape g u G) : Shape g u (F*G) where
  coal := b.coal.comp a.coal
  empty := by rw [Module.End.mul_apply,b.empty,a.empty]
  unit := by rw [Module.End.mul_apply,b.unit,a.unit]
  deg n x hx := a.deg n _ (b.deg n x hx)
  norm x hx := a.norm _ (b.norm x hx)

theorem shape_sigma (g c : A → ℤ) (hc : c u = 0) :
    Shape g u (parity (k:=k) c) where
  coal := parity_coal c
  empty := parity_one c
  unit := by rw [parity_word]; simp [degree,hc,sign_zero]
  deg n x hx := diagonal c (fun w => degree g w = n) x hx
  norm x hx := diagonal c (fun w => u ∈ w ∧ 2 ≤ w.length) x hx

theorem shape_expand {f : Co k A} (a : Graded g g f) (b : Strict u u f) :
    Shape g u (expand f) where
  coal := expand_is_coalgebra f
  empty := expand_empty f
  unit := by rw [expand_singleton,b.unit,letter_single,one_smul]
  deg n x hx := by
    apply map_mem_of_single
    intro w hw
    have t : degree g (FreeMonoid.toList w) = n :=
      (Finsupp.mem_supported k x).mp hx hw
    rw [← t]
    exact expand_word_grade f g g a _
  norm _ hx := expand_preserves_degenerate f b.higher b.unit hx

theorem Shape.graded (a : Shape g u G) : Graded g g (Characteristic.read G) :=
  fun w _ => grade_core (a.deg _ _ (word_grade g w))

theorem Shape.strict (a : Shape g u G) : Strict u u (Characteristic.read G) where
  unit := by rw [Characteristic.read,a.unit,corestrict_word]
  higher w h n := corestrict_atLeast_two
    (supported_imp (a.norm (word w) (supported_word ⟨h,n⟩)) (fun _ p => p.2))

theorem tangent (a : Triangular (G-1) e) (x y : A)
    (h : Characteristic.read G [x] y - Finsupp.single x (1:k) y ≠ 0) :
    e x < e y := by
  have b : coeff [y] ((G-1) (word [x])) ≠ 0 := by
    rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,← corestrict_coeff,
      ← corestrict_coeff,corestrict_word]
    exact h
  have w := a [y] [x] b
  simpa [exteriorTotal] using w

variable [CharZero k]

theorem Shape.travel (a : Shape g u G) (N : LocallyNilpotent (G-1)) (t : k) :
    Shape g u (flow G N t) where
  coal := LinearMap.ext (coprod G N deconcat a.coal.apply t)
  empty := fixes G N _ a.empty t
  unit := fixes G N _ a.unit t
  deg n x hx := preserves G N (a.deg n) x hx t
  norm x hx := preserves G N a.norm x hx t

#print axioms shape_expand
#print axioms shape_sigma
#print axioms Shape.travel
#print axioms Shape.strict
#print axioms tangent
end HigherReconstruction.OddRoof.Taylor.Midpoint
end

/-! A midpoint of strict gauges on the two given suspended bar
differentials. Its correction is on the right, at the source. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Midpoint
open BarTriangular BarCoderivation BarMarked BarVariation BarDesuspension
open HHBarMap Characteristic.Unfold ContactFormal.BarLog ContactFormal.BarLog.Middle
open scoped TensorProduct
variable {k A : Type*} [Field k] {e : A → ℕ} {g c : A → ℤ}
  {F G : Module.End k (Words k A)}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500


variable [CharZero k]
variable {u : A} {b d : Module.End k (Words k A)}

theorem fixed_gauge (a : Shape g u G) (lo : Triangular (G-1) e)
    (bound : ∃ n, ∀ x, e x ≤ n) (ec : c u = 0) (comp : G*b = d*G)
    (src : b * parity c = parity c * b) (dst : d * parity c = parity c * d) :
    ∃ H : Module.End k (Words k A), Shape g u H ∧ Triangular (H-1) e ∧
      H*b = d*H ∧ H * parity c = parity c * H := by
  obtain ⟨n,hn⟩ := bound
  let σ : Module.End k (Words k A) := parity c
  let C := σ * G * σ
  have eC : C * b = d * C := by
    change σ * G * σ * b = d * (σ * G * σ)
    change b * σ = σ * b at src
    change d * σ = σ * d at dst
    calc
      _ = σ * G * (b * σ) := by rw [src,mul_assoc (σ * G)]
      _ = σ * (G * b) * σ := by simp only [mul_assoc]
      _ = (σ * d) * (G * σ) := by rw [comp]; simp only [mul_assoc]
      _ = _ := by rw [← dst]; simp only [mul_assoc]
  have N : LocallyNilpotent (G-1) := triangular_locally_nilpotent _ e n hn lo
  have inj : Function.Injective G := by
    have l : Function.LeftInverse (undo G N) G :=
      fun x => LinearMap.congr_fun (undo_left G N) x
    exact l.injective
  let T := undo G N * C
  have E : G*T = C := by
    unfold T
    rw [← mul_assoc,undo_right,one_mul]
  have stab : T*b = b*T := by
    have m : G * (T*b) = G * (b*T) := by
      rw [← mul_assoc,E,eC,← mul_assoc G b,comp,mul_assoc,E]
    exact LinearMap.ext (fun x => inj (LinearMap.congr_fun m x))
  have sh : Shape g u σ := shape_sigma g c ec
  have st : Shape g u T := (a.travel N (-1)).mul ((sh.mul a).mul sh)
  have low : Triangular (T-1) e :=
    flag_mul e (flag_flow e lo N (-1)) (conjugate_flag c lo)
  have nt : LocallyNilpotent (T-1) := triangular_locally_nilpotent _ e n hn low
  let S := mid T nt
  have sc : S*b = b*S := transport T nt b stab (2:k)⁻¹
  refine ⟨G*S,a.mul (st.travel nt (2:k)⁻¹),flag_mul e lo (flag_flow e low nt (2:k)⁻¹),?_,
    symmetric G T σ nt (reflected c) inj E⟩
  rw [mul_assoc,sc,← mul_assoc,comp,mul_assoc]

omit [CharZero k] in
/-- The local log uses the same bound on x and its reflection, with
no interchange of an infinite sum and a linear action. -/
theorem log_commuting (N : LocallyNilpotent (G-1)) (a : G*F = F*G) :
    logarithm (G-1) N * F = F * logarithm (G-1) N := by
  have c : Commute (G-1) F := by
    change (G-1) * F = F * (G-1)
    rw [sub_mul,mul_sub,a,one_mul,mul_one]
  apply LinearMap.ext
  intro x
  let q := max (localBound (G-1) N (F x)) (localBound (G-1) N x)
  rw [Module.End.mul_apply,Module.End.mul_apply,logarithm_eq _ N (F x) q (le_max_left _ _),
    logarithm_eq _ N x q (le_max_right _ _)]
  simp only [logAt,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y => (binomial k i).derivative.eval 0 • y)
    (LinearMap.congr_fun (c.pow_left i).eq x)

#print axioms fixed_gauge
#print axioms log_commuting
end HigherReconstruction.OddRoof.Taylor.Midpoint
end
