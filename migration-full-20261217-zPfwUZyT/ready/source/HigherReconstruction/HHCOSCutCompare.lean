import HigherReconstruction.HHCOSCutLabel
import HigherReconstruction.HHCOSSpanPath

/-!
# Recover the actual algebra label of a good-cut path

The cohomology square below reads the map of a specific path. An
existential label chosen independently of that path would not suffice.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q} {c : ℤ} (h : c ≤ 0)
  {T : Words k A →ₗ[k] P₁.Trunc c} {F : Letters k A →ₗ[k] P₁.Trunc c}
  {T' : Words k B →ₗ[k] P₂.Trunc c} {F' : Letters k B →ₗ[k] P₂.Trunc c}
  (a : P₁.IsTruncationModel h M T F)
  (b : P₂.IsTruncationModel h N T' F')
  (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
  (co : Function.Bijective M.zeroCoordinates)
  (co' : Function.Bijective N.zeroCoordinates)
  (p : Zigzag (truncated P₁ c) (truncated P₂ c))


def Reads (h : c ≤ 0) (p : Zigzag (truncated P₁ c) (truncated P₂ c)) : Prop :=
  ∀ z, projectTrunc P₂ h (p.equiv 0 z) = φ (projectTrunc P₁ h z)

def CutOver (P₁ : DGSide U₁ Q₁) (P₂ : DGSide U Q) (h : c ≤ 0) : Prop :=
  ∃ p : Zigzag (truncated P₁ c) (truncated P₂ c), Reads φ h p

theorem Over.cut (e : Over φ P₁ P₂) : CutOver φ P₁ P₂ h := by
  obtain ⟨q,r⟩ := e
  exact ⟨q.cut c,(q.cut_over h φ).mpr r⟩

def Tracks (f : Arrow M N) : Prop :=
  ∀ q (x : Top k M.g q), classes (cut_taylor b) n q (topUnary q f.grade x) =
    p.equiv (q+1) (classes (cut_taylor a) m q x)

theorem compare_cut :
    ∃ f : Arrow M N, f.f [] = 0 ∧ Function.Bijective (unary f.f) ∧ Tracks h a b m n p f :=
  compare_path p (cut_taylor a) (cut_taylor b) m n
    (cut_classes_bijective a m) (cut_classes_bijective b n)

include a m co in
theorem cut_projection_onto : Function.Surjective (projectTrunc P₁ h) := by
  intro y
  obtain ⟨x,hx⟩ := co.surjective y
  exact ⟨classes (cut_taylor a) m (-1) x,(cut_class_zero a m x).trans hx⟩

theorem reads_unique (ψ : R ≃ₐ[k] S) (onto : Function.Surjective (projectTrunc P₁ h))
    (r : Reads φ h p) (s : Reads ψ h p) : φ = ψ := by
  apply AlgEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact (r x).symm.trans (s x)

def πTruncAt (P : DGSide U Q) (h : c ≤ 0) (i : ℤ) : H (truncated P c) i →ₗ[k] S :=
  (At.boundaries (P.truncW c) (P.truncD c) i).liftQ
    ((P.truncπ h).toLinearMap.comp (At.cycles (P.truncW c) (P.truncD c) i).subtype) (by
      rintro x ⟨y,_,e⟩
      exact (congrArg (P.truncπ h) e.symm).trans (P.truncπ_d h y))

theorem πTruncAt_class (i : ℤ) (x : Top k N.g i) :
    πTruncAt P₂ h (i+1) (classes (cut_taylor b) n i x) = N.proj x.val := by
  change P₂.truncπ h (T' (letter x.val)) = N.proj x.val
  rw [cut_letter b,model_augmentation h b]

theorem reads_at (f : Arrow M N) (iso : Function.Bijective (unary f.f))
    (t : Tracks h a b m n p f) (i : ℤ) (z : H (truncated P₁ c) i) :
    πTruncAt P₂ h i (p.equiv i z) = induced f co co' iso m n (πTruncAt P₁ h i z) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, i = q+1 := ⟨i-1,by omega⟩
  obtain ⟨x,rfl⟩ := (cut_classes_bijective a m q).surjective z
  rw [← t q x,πTruncAt_class h b n,πTruncAt_class h a m]
  exact (scalar_project f co x.val).symm

theorem reads_induced (f : Arrow M N) (iso : Function.Bijective (unary f.f))
    (t : Tracks h a b m n p f) : Reads (induced f co co' iso m n) h p :=
  reads_at h a b m n co co' p f iso t 0

include co co' in
theorem tracks_label (f : Arrow M N) (iso : Function.Bijective (unary f.f))
    (t : Tracks h a b m n p f) :
    Reads φ h p ↔ Realizes φ M N f.f := by
  have r := reads_induced h a b m n co co' p f iso t
  constructor
  · intro e
    have eq := reads_unique φ h p _ (cut_projection_onto h a m co) e r
    rw [eq]
    exact induced_realizes f co co' iso m n
  · intro e
    rwa [← induced_unique φ f co co' iso m n e]

end HigherReconstruction.HHPrimitive.COS
