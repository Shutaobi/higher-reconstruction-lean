import HigherReconstruction.OddRoofPack

/-! The Taylor differential as an actual linear operator on the full product;
the normalized graded submodule and its square-zero restricted differential. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 600000

def packL (g : A → ℤ) (p : ℤ) : Co k A →ₗ[k] Characteristic.Op k A where
  toFun := pack g p
  map_add' f h := by
    apply ext_word
    intro w
    rw [LinearMap.add_apply,pack_cuts,pack_cuts,pack_cuts,← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,m,r⟩ _
    simp only [markAt,Pi.add_apply,map_add,mul_add,add_mul]
  map_smul' c f := by
    apply ext_word
    intro w
    change pack g p (c • f) (word w) = c • pack g p f (word w)
    rw [pack_cuts,pack_cuts]
    generalize allCuts w = L
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨l,m,r⟩ := a
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,smul_add]
      simp only [markAt,Pi.smul_apply,map_smul,mul_smul_comm,smul_mul_assoc]

def readL : Characteristic.Op k A →ₗ[k] Co k A where
  toFun := Characteristic.read
  map_add' D E := by
    funext w
    rw [Characteristic.read,LinearMap.add_apply,map_add]
    rfl
  map_smul' c D := by
    funext w
    rw [Characteristic.read,LinearMap.smul_apply,map_smul]
    rfl

def δ (D : RawDG k g) (p : ℤ) : Module.End k (Co k A) :=
  readL.comp ((D.bar.diff p).comp (packL g p))

theorem δ_eval (D : RawDG k g) (p : ℤ) (f : Co k A) :
    δ D p f = differential g D.m p f := by
  change Characteristic.read (D.bar.diff p (pack g p f)) = _
  rw [read_differential]
  rw [← D.b_read]
  rfl

theorem δ_grade (D : RawDG k g) {f : Co k A} (gf : ArrayGraded g p f) :
    ArrayGraded g (p+1) (δ D p f) :=
  (D.bar.diff_form (pack_form gf)).read_grade

theorem δ_square (D : RawDG k g) {f : Co k A} (gf : ArrayGraded g p f) :
    δ D (p+1) (δ D p f) = 0 := by
  rw [δ_eval,δ_eval,← D.b_read]
  exact differential_square D.bar gf

def nc (k : Type*) [Field k] (g : A → ℤ) (u : A) (p : ℤ) : Submodule k (Co k A) where
  carrier := {f | norm u f ∧ ArrayGraded g p f}
  zero_mem' := ⟨fun _ _ => rfl,by intro w a h; simp at h⟩
  add_mem' := by
    classical
    rintro f h ⟨nf,gf⟩ ⟨nh,gh⟩
    refine ⟨fun w hw => ?_,fun w a ha => ?_⟩
    · rw [Pi.add_apply,nf w hw,nh w hw,add_zero]
    · rcases Finset.mem_union.mp (Finsupp.support_add ha) with h|h
      · exact gf w a h
      · exact gh w a h
  smul_mem' := by
    rintro c f ⟨nf,gf⟩
    refine ⟨fun w hw => ?_,fun w a ha => gf w a (Finsupp.support_smul ha)⟩
    rw [Pi.smul_apply,nf w hw,smul_zero]

variable {u : A} {D : RawDG k g}

theorem UnitalZero.stable (h : UnitalZero D u) {f : Co k A} (hf : f ∈ nc k g u p) :
    δ D p f ∈ nc k g u (p+1) := by
  refine ⟨?_,δ_grade D hf.2⟩
  rw [δ_eval]
  exact norm.differential hf.1 hf.2 h

def normalizedD (h : UnitalZero D u) (p : ℤ) :
    nc k g u p →ₗ[k] nc k g u (p+1) :=
  (δ D p).restrict (fun _ => h.stable)

theorem normalizedD_square (h : UnitalZero D u) (p : ℤ) :
    (normalizedD h (p+1)).comp (normalizedD h p) = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact δ_square D f.property.2

#print axioms δ_eval
#print axioms δ_grade
#print axioms δ_square
#print axioms UnitalZero.stable
#print axioms normalizedD_square
end HigherReconstruction.OddRoof.Taylor
