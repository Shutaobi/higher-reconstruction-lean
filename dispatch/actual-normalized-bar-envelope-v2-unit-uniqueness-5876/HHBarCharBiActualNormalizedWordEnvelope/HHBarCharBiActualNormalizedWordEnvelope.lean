import HigherReconstruction.HHBarCharBiActualTopExplicitPiecesRead
import HigherReconstruction.HHBarCharBiActualNormalizedSlotNaturality

/-! Exact old Finsupp basis read: the two right suspension signs cancel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary FormalDiagonalHessian

universe u v
variable {k : Type u} {A I : Type v} [Field k] [Fintype I] {g : A → ℤ}

def actualNormalizedAtomIndex (g : A → ℤ) (n : ℕ) (a c : A) (w : List A) (hw : w.length=n) :
    actualTopWordIndexSet g n ((g a+1)+degree g w+(g c+1)) :=
  ⟨FreeMonoid.ofList ([a]++w++[c]),by
    refine ⟨?_,?_⟩
    · change ([a]++w++[c]).length=n+2
      simp only [List.length_append,List.length_singleton,hw]
      omega
    · change degree g ([a]++w++[c])=(g a+1)+degree g w+(g c+1)-2
      have ha : degree g [a]=g a := by simp [degree]
      have hc : degree g [c]=g c := by simp [degree]
      rw [degree_append,degree_append,ha,hc]
      omega⟩

def normalizedAtomPieces (g : A → ℤ) (n : ℕ) (a c : A) (w : List A) (hw : w.length=n) :
    ActualTopWordPieces (actualNormalizedAtomIndex g n a c w hw) :=
  ⟨a,w,c,rfl,hw,rfl⟩

def actualNormalizedAtomTopCell (D : RawDG k g) (n : ℕ) (a c : A) (w : List A) (hw : w.length=n) :
    (actualTopLengthComplex D n).X ((g a+1)+degree g w+(g c+1)) :=
  koszulSign k (g c+1) • actualTopBasisWord (actualNormalizedAtomIndex g n a c w hw)

variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)

theorem actualNormalizedAtomTopCell_val (n : ℕ) (a c : A) (w : List A) (hw : w.length=n) :
    (actualNormalizedAtomTopCell D n a c w hw).val =
      letter (F.encode _ (actualFrameAtom F a)) * word w *
        letter (θ g 1 (F.encode _ (actualFrameAtom F c))) := by
  have ha : letter (letter₀ k a) = (word [a] : V k A) := by
    rw [letter₀,letter_single,one_smul]
  have hc : letter (letter₀ k c) = (word [c] : V k A) := by
    rw [letter₀,letter_single,one_smul]
  have ht : θ g 1 (letter₀ k c) = koszulSign k (g c+1) • letter₀ k c := by
    rw [theta_grade _ (atom_grade _ _),one_mul]
  let j := actualNormalizedAtomIndex g n a c w hw
  have hj : (actualTopBasisWord j : actualTopLengthPiece k g n _).val =
      word (k:=k) [a] * word w * word [c] := by
    rw [actualTopBasisWord_val]
    change word (k:=k) ([a]++w++[c]) = _
    simp only [word_append]
  change koszulSign k (g c+1) •
    (actualTopBasisWord j : actualTopLengthPiece k g n _).val = _
  rw [hj,actualFrameAtom_encode,actualFrameAtom_encode,ht,map_smul,mul_smul_comm,ha,hc]

variable {b : I → P k I} {α : Morphism (RingHom.id k) B (ordinaryAlgebra b)}
variable {hi : ∀ n, Function.Injective (α.f.app n)} (N : ModuleR (enveloped α hi).source)

def actualEnvelopePieceValue {n : ℕ} {q : ℤ} (p : ℤ)
    (f : ∀ s : ℤ, (actualMiddleComplex D n).X s →ₗ[k] (N.c ()).X (p+s))
    {i : actualTopWordIndexSet g n q} (w : ActualTopWordPieces i) : (N.c ()).X (p+q) :=
  koszulSign k (g w.lastAtom+1) •
    actualNormalizedSlotValue N p (by have h := w.ordinary_degree; omega) rfl
      (f (degree g w.middleWord) (actualMiddleWord D n w.middleWord w.middle_length))
      (actualFrameAtom F w.lastAtom) (actualFrameAtom F w.firstAtom)

def extendActualMiddleEnvelope (n : ℕ) (p q : ℤ)
    (f : ∀ s : ℤ, (actualMiddleComplex D n).X s →ₗ[k] (N.c ()).X (p+s)) :
    (actualTopLengthComplex D n).X q →ₗ[k] (N.c ()).X (p+q) :=
  extendActualTopWordValues (fun i =>
    actualEnvelopePieceValue F N p f (actualTopWordPieces i))

theorem extendActualMiddleEnvelope_ofPieces {n : ℕ} {q : ℤ} (p : ℤ)
    (f : ∀ s : ℤ, (actualMiddleComplex D n).X s →ₗ[k] (N.c ()).X (p+s))
    {i : actualTopWordIndexSet g n q} (w : ActualTopWordPieces i) :
    extendActualMiddleEnvelope F N n p q f (actualTopBasisWord i) =
      actualEnvelopePieceValue F N p f w :=
  (extendActualTopWordValues_basis _ i).trans
    (congrArg (actualEnvelopePieceValue F N p f) (actualTopWordPieces_eq (actualTopWordPieces i) w))

theorem extendActualMiddleEnvelope_normalizedAtoms (n : ℕ) (p : ℤ)
    (f : ∀ s : ℤ, (actualMiddleComplex D n).X s →ₗ[k] (N.c ()).X (p+s))
    (a c : A) (w : List A) (hw : w.length=n) :
    extendActualMiddleEnvelope F N n p _ f (actualNormalizedAtomTopCell D n a c w hw) =
      actualNormalizedSlotValue N p (by omega) rfl
        (f (degree g w) (actualMiddleWord D n w hw)) (actualFrameAtom F c) (actualFrameAtom F a) := by
  rw [actualNormalizedAtomTopCell,map_smul,
    extendActualMiddleEnvelope_ofPieces F N p f (normalizedAtomPieces g n a c w hw)]
  have hs : koszulSign k (g c+1) * koszulSign k (g c+1) = 1 := by
    unfold koszulSign
    split <;> simp
  change koszulSign k (g c+1) • (koszulSign k (g c+1) • _) = _
  rw [smul_smul,hs,one_smul]
  rfl

#print axioms actualNormalizedAtomTopCell_val
#print axioms extendActualMiddleEnvelope_ofPieces
#print axioms extendActualMiddleEnvelope_normalizedAtoms
end HigherReconstruction.Characteristic.DiagonalBar
