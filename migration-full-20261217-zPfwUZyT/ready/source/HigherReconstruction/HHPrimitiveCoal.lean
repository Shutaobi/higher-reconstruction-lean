import HigherReconstruction.HHPrimitiveStageView

/-!
# §4: recovering every coefficient of a normalized coalgebra map

The difference of two coalgebra maps is a relative coderivation.  This
gives Taylor uniqueness and existence for the concrete (non-completed)
tensor coalgebra, including the empty tensor.  Record the scalar, unit,
degree and degeneracy properties invariant under composition and inversion;
the bar identity is a separate condition since the graded inclusions are
not generally chain maps.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


variable {C : Type u} {P : Model k C R}

def extract (F : Words k A →ₗ[k] Words k B) : Arrays k A B :=
  fun w => corestrict (F (word w))

theorem extract_empty {F : Words k A →ₗ[k] Words k B} (one : F 1 = 1) :
    extract F [] = 0 := by
  rw [extract,word_nil,one,← word_nil,corestrict_word]

theorem coal_diff {F G : Words k A →ₗ[k] Words k B}
    (cf : deconcat.comp F = (TensorProduct.map F F).comp deconcat)
    (cg : deconcat.comp G = (TensorProduct.map G G).comp deconcat) :
    Relative F G (F-G) := by
  have h : TensorProduct.map (F-G) F + TensorProduct.map G (F-G) =
      TensorProduct.map F F - TensorProduct.map G G := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.add_apply,LinearMap.sub_apply,TensorProduct.map_tmul,
      TensorProduct.sub_tmul,TensorProduct.tmul_sub]
    abel
  unfold Relative
  rw [LinearMap.comp_sub,cf,cg,h,LinearMap.sub_comp]

theorem expand_extract (F : Words k A →ₗ[k] Words k B) (one : F 1 = 1)
    (cf : deconcat.comp F = (TensorProduct.map F F).comp deconcat) :
    expand (extract F) = F := by
  apply sub_eq_zero.mp
  apply (coal_diff (expand_is_coalgebra _) cf).detect (expand_empty _) one
  rw [LinearMap.comp_sub,corestrict_expand]
  apply sub_eq_zero.mpr
  apply ext_word
  intro w
  rw [taylor_word,LinearMap.comp_apply]
  cases w with
  | nil => exact (extract_empty one).symm
  | cons => rfl

theorem extract_expand (f : Arrays k A B) (e : f [] = 0) : extract (expand f) = f := by
  funext w
  change (corestrict.comp (expand f)) (word w) = f w
  rw [corestrict_expand,taylor_word]
  cases w with
  | nil => exact e.symm
  | cons => rfl

structure Coal (M : Model k A R) (N : Model k B R) (F : Words k A →ₗ[k] Words k B) : Prop where
  one : F 1 = 1
  comul : deconcat.comp F = (TensorProduct.map F F).comp deconcat
  wt : ∀ j, (HigherReconstruction.BarTriangular.project N.g j).comp F = F.comp (HigherReconstruction.BarTriangular.project M.g j)
  unit : F (word [M.u]) = word [N.u]
  deg : ∀ {x}, x ∈ Degenerate k M.u → F x ∈ Degenerate k N.u
  tau : N.τ.comp F = M.τ

namespace Coal
variable {F : Words k A →ₗ[k] Words k B} {G : Words k B →ₗ[k] Words k C}

theorem of_array {f : Arrays k A B} (gr : Graded M.g N.g f)
    (st : Strict M.u N.u f) (id0 : M.UnaryOnH0 N f) : Coal M N (expand f) where
  one := expand_empty f
  comul := expand_is_coalgebra _
  wt := expand_commutes_project f M.g N.g gr
  unit := by rw [expand_singleton,st.unit,letter_single,one_smul]
  deg := expand_preserves_degenerate f st.higher st.unit
  tau := M.τ_expand N gr id0

theorem comp (g : Coal N P G) (f : Coal M N F) : Coal M P (G.comp F) where
  one := by rw [LinearMap.comp_apply,f.one,g.one]
  comul := by
    have h : TensorProduct.map (G.comp F) (G.comp F) =
        (TensorProduct.map G G).comp (TensorProduct.map F F) := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply,TensorProduct.map_tmul]
    rw [← LinearMap.comp_assoc,g.comul,LinearMap.comp_assoc,f.comul,h,LinearMap.comp_assoc]
  wt j := by rw [← LinearMap.comp_assoc,g.wt,LinearMap.comp_assoc,f.wt,LinearMap.comp_assoc]
  unit := by rw [LinearMap.comp_apply,f.unit,g.unit]
  deg := fun hx => g.deg (f.deg hx)
  tau := by rw [← LinearMap.comp_assoc,g.tau,f.tau]

theorem expand_eq (f : Coal M N F) : expand (extract F) = F :=
  expand_extract _ f.one f.comul

theorem grade (f : Coal M N F) : Graded M.g N.g (extract F) := by
  intro w _ b hb
  have e := LinearMap.congr_fun (f.wt (degree M.g w)) (word w)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,project_grade _ (word_grade _ _),if_pos rfl] at e
  have nz := Finsupp.mem_support_iff.mp hb
  rw [extract,corestrict_coeff,coeff_eval,← e] at nz
  change (Finsupp.filter (fun x => degree N.g (FreeMonoid.toList x) = degree M.g w)
    (F (word w))) (FreeMonoid.ofList [b]) ≠ 0 at nz
  rw [Finsupp.filter_apply] at nz
  split at nz
  next h =>
    change degree N.g [b] = degree M.g w at h
    simpa [degree] using h
  next => exact (nz rfl).elim

theorem strict (f : Coal M N F) : Strict M.u N.u (extract F) where
  unit := by rw [extract,f.unit,corestrict_word]
  higher := by
    intro w hu hn
    apply Finsupp.ext
    intro b
    rw [extract,corestrict_coeff,coeff_eval,Finsupp.zero_apply]
    by_contra nz
    have hx := f.deg (x := word w) (supported_word ⟨hu,hn⟩)
    have he := (Finsupp.mem_supported k _).mp hx (Finsupp.mem_support_iff.mpr nz)
    exact (by simp : ¬ 2 ≤ [b].length) he.2

theorem id0 (f : Coal M N F) : M.UnaryOnH0 N (extract F) := by
  intro a _
  have e := LinearMap.congr_fun f.tau (word [a])
  rw [Model.τ_word] at e
  exact e

theorem transition (f : Coal M N F) (chain : N.b.comp F = F.comp M.b) :
    ∃ t : Transition M N, t.f [] = 0 ∧ expand t.f = F := by
  refine ⟨⟨extract F,f.grade,f.strict,f.id0,?_⟩,extract_empty f.one,f.expand_eq⟩
  rw [f.expand_eq,chain]

end Coal
#print axioms expand_extract
#print axioms Coal.comp
#print axioms Coal.transition
end HigherReconstruction.HHPrimitive

