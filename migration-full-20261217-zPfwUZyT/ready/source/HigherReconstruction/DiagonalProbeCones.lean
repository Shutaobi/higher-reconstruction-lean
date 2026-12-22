import HigherReconstruction.DiagonalResidueAxis

/-!
# The cone projection is a chain map

The j-th factor is Cone(1−s : Hom(U,(S/I)[aⱼ]) → Hom(U,(S/I)[aⱼ])),
where aⱼ is the length of the old exterior monomial. There are 2^n
factors. We use a finite product in coordinates; each component is
the actual Hom into the shifted zero-differential object S/I.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal CompletedDiagonalOperators
open DiagonalWeights DiagonalCurved DiagonalPowerBoxes DiagonalTower
open DiagonalRect DiagonalExterior DiagonalPhi DiagonalEnd ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {M : Type (max u v)} [AddCommGroup M] [Module (S k I) M]
    [Module (Coeff k I) M] [IsScalarTower (Coeff k I) (S k I) M]
    {F : MvPowerSeries I (Periodic k)} (h : Nonlinear F)
    (U : Object (Coeff k I) (S k I) M (period * put (difference F)))

abbrev rows (a : ℤ) := hom U (residue F h.zero a)

omit [IsScalarTower (Coeff k I) (S k I) M] [CharZero k] in
theorem rows_d (a n : ℤ) (f : (rows h U a).X n) (x : M) :
    ((rows h U a).d n f).val x = -twist n (f.val (U.D x)) := by
  exact (hom_apply U (residue F h.zero a) n f x).trans (zero_sub _)

def out (i : (adapted F).idx) (n m a : ℤ) (e : n+(adapted F).w i = m+a) :
    (hom U (diagonal F)).X n →ₗ[Coeff k I] (rows h U a).X m where
  toFun f := ⟨(test (adapted F) i).comp f.val,by
    intro l x hx
    have ht := test_mem (adapted F) i _ _ (f.property l x hx)
    rw [show l+n+(adapted F).w i=l+m+a by omega] at ht
    exact ht⟩
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add (test (adapted F) i) (f.val x) (g.val x)
  map_smul' c f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change test (adapted F) i (c • f.val x) = c • test (adapted F) i (f.val x)
    rw [← IsScalarTower.algebraMap_smul (S k I) c,map_smul,IsScalarTower.algebraMap_smul]

def first (j : Leg I) (n : ℤ) := out h U (Sum.inl j) n n (len I j) rfl
def second (j : Leg I) (n : ℤ) := out h U (Sum.inr j) n (n+1) (len I j)
  (show n+(len I j+1)=n+1+len I j by omega)

abbrev block (j : Leg I) := cone (rows h U (len I j)) (1-ratio)

def blocks : Cochain.{max u v,max u v} (Coeff k I) where
  X n := ∀ j : Leg I, (block h U j).X n
  d n := LinearMap.pi (fun j => ((block h U j).d n).comp (LinearMap.proj j))
  dd n f := funext fun j => (block h U j).dd n (f j)

variable [DecidableEq I]

def toBlock (j : Leg I) : Chain (hom U (diagonal F)) (block h U j) where
  app n := (first h U j n).prod (second h U j n)
  comm n f := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change (((rows h U (len I j)).d n (first h U j n f)).val x +
        (1-ratio : Coeff k I) • hi F j (f.val x)) =
        lo F j (((hom U (diagonal F)).d n f).val x)
      rw [rows_d,hom_apply,map_sub,twist_map]
      change -twist n (lo F j (f.val (U.D x))) + _ =
        lo F j (DDelta F (f.val x)) - _
      rw [lo_d F h]
      abel
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change -(((rows h U (len I j)).d (n+1) (second h U j n f)).val x) =
        hi F j (((hom U (diagonal F)).d n f).val x)
      rw [rows_d,hom_apply,map_sub,twist_map,twist_succ]
      change -(-(-twist n (hi F j (f.val (U.D x))))) =
        hi F j (DDelta F (f.val x)) - _
      rw [hi_d F h]
      abel

def toBlocks : Chain (hom U (diagonal F)) (blocks h U) where
  app n := LinearMap.pi (fun j => (toBlock h U j).app n)
  comm n f := funext fun j => (toBlock h U j).comm n f

#print axioms toBlock
#print axioms toBlocks
end
end HigherReconstruction.DiagonalResidue
