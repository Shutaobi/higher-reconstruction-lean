import HigherReconstruction.HHBarCharEmpty

/-!
# §2.3: all coefficients and the tensor-coalgebra presentation agree

There is no finiteness requirement on the number of Taylor components:
the domain of the coordinate arrays is the set of all words, and the
empty word is retained. Only evaluation on a given finite tensor uses a
finite sum.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


variable {D : Op k A}

def ArrayGraded (g : A → ℤ) (p : ℤ) (c : List A → Letters k A) : Prop :=
  ∀ w, ∀ a ∈ (c w).support, g a = degree g w + p

def pack (g : A → ℤ) (p : ℤ) (c : List A → Letters k A) : Op k A :=
  put g p (c []) + marked LinearMap.id (signOp g p) c

def read (D : Op k A) (w : List A) := corestrict (D (word w))

theorem pack_read (g : A → ℤ) (p : ℤ) (c : List A → Letters k A) :
    read (pack g p c) = c := by
  have h : corestrict.comp (marked (LinearMap.id : Op k A) (signOp g p) c) =
      BarVariation.taylor c := marked_corestrict (F:=LinearMap.id) (G:=signOp g p) rfl (signOp_one g p) rfl (parity_counital _) c
  funext w
  rw [read,pack,LinearMap.add_apply,map_add,put_read,counit_word,
    ← LinearMap.comp_apply,h,taylor_word]
  cases w with
  | nil => simp
  | cons => simp

theorem pack_relative (g : A → ℤ) (p : ℤ) (c : List A → Letters k A) :
    Relative LinearMap.id (signOp g p) (pack g p c) := by
  have h : Relative (LinearMap.id : Op k A) (signOp g p)
      (marked LinearMap.id (signOp g p) c) := marked_relative id_coal (parity_coal _) _
  rw [Relative,pack,LinearMap.comp_add,put_relative,h,TensorProduct.map_add_left,
    TensorProduct.map_add_right]
  simp only [LinearMap.add_comp]
  abel

theorem Form.read_pack (f : Form g p D) : pack g p (read D) = D := by
  apply Relative.ext (pack_relative _ _ _) f.2 rfl (signOp_one _ _)
  apply ext_word
  intro w
  exact congrFun (pack_read g p (read D)) w

theorem Form.read_grade (f : Form g p D) : ArrayGraded g p (read D) := by
  intro w a ha
  have nz := Finsupp.mem_support_iff.mp ha
  rw [read,corestrict_coeff,coeff_eval] at nz
  have e : degree g [a] = degree g w+p :=
    (Finsupp.mem_supported k _).mp (f.1 w) (Finsupp.mem_support_iff.mpr nz)
  simpa [degree] using e

private theorem list_mem {M : Type*} [AddCommGroup M] [Module k M] (U : Submodule k M)
    (l : List M) (h : ∀ x ∈ l, x ∈ U) : l.sum ∈ U := by
  induction l with
  | nil => exact U.zero_mem
  | cons a l ih => exact U.add_mem (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem pack_form {c : List A → Letters k A} (h : ArrayGraded g p c) :
    Form g p (pack g p c) := by
  have f : Form g p (put g p (c [])) := put_form g p _ (letter_grade (by
    simpa [degree] using h []))
  refine ⟨?_,pack_relative g p c⟩
  intro w
  rw [pack,LinearMap.add_apply]
  apply Submodule.add_mem _ (f.1 w)
  rw [marked_word]
  apply list_mem
  intro y hy
  obtain ⟨⟨l,u,r⟩,m,rfl⟩ := List.mem_map.mp hy
  obtain ⟨e,_⟩ := mem_insertionSites.mp m
  subst w
  rw [degree_append,degree_append,show degree g l + degree g u + degree g r + p =
    degree g l + (degree g u+p) + degree g r by omega]
  simp only [markAt,signOp_word,LinearMap.id_apply]
  exact grade_mul (grade_mul (Submodule.smul_mem _ _ (word_grade g l))
    (letter_grade (h u))) (word_grade g r)

def coordinates (k : Type*) [Field k] (g : A → ℤ) (p : ℤ) :
    (forms k g p) ≃ {c : List A → Letters k A // ArrayGraded g p c} where
  toFun D := ⟨read D.val,Form.read_grade D.property⟩
  invFun c := ⟨pack g p c.val,pack_form c.property⟩
  left_inv D := Subtype.ext (Form.read_pack D.property)
  right_inv c := Subtype.ext (pack_read g p c.val)

#print axioms coordinates
end HigherReconstruction.Characteristic
