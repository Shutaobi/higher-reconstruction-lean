import HigherReconstruction.HHBarCharBiActualMiddleBiactionExtension

/-! The actual homogeneous frame and middle spaces have the exact
supported word bases used by the existing normalized atom read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalOrdinary

universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)

def frameSlotIndices (g : A → ℤ) (r : ℤ) : Set A := {i | g i=r-1}

private def frameSlotEncode (r : ℤ) :
    B.c.X r →ₗ[k] ↥(Finsupp.supported k k (frameSlotIndices g r)) :=
  LinearMap.codRestrict _ (F.encode r) fun x =>
    (Finsupp.mem_supported k _).mpr (F.grade x)

private def frameSlotEncodeEquiv (r : ℤ) :
    B.c.X r ≃ₗ[k] ↥(Finsupp.supported k k (frameSlotIndices g r)) :=
  LinearEquiv.ofBijective (frameSlotEncode F r)
    ⟨fun _ _ h => F.injective r (congrArg Subtype.val h), fun y => by
      have hg : Grade g (r-1) y.val := (Finsupp.mem_supported k _).mp y.property
      obtain ⟨x,hx⟩ := F.onto hg
      exact ⟨x,Subtype.ext hx⟩⟩

def actualFrameSlotCoordinates (r : ℤ) : B.c.X r ≃ₗ[k] (↥(frameSlotIndices g r) →₀ k) :=
  (frameSlotEncodeEquiv F r).trans (Finsupp.supportedEquivFinsupp (R:=k) (frameSlotIndices g r))

theorem actualFrameSlotCoordinates_single (r : ℤ) (i : frameSlotIndices g r) :
    F.encode r ((actualFrameSlotCoordinates F r).symm (Finsupp.single i 1)) = letter₀ k i.val := by
  let z : ↥(Finsupp.supported k k (frameSlotIndices g r)) :=
    (Finsupp.supportedEquivFinsupp (R:=k) (frameSlotIndices g r)).symm (Finsupp.single i (1:k))
  have h := congrArg (fun v : ↥(Finsupp.supported k k (frameSlotIndices g r)) => v.val)
    ((frameSlotEncodeEquiv F r).apply_symm_apply z)
  exact h.trans (Finsupp.supportedEquivFinsupp_symm_single (R:=k) _ i (1:k))

theorem actualFrameSlotCoordinates_atom (i : A) :
    (actualFrameSlotCoordinates F (g i+1)).symm
      (Finsupp.single ⟨i,by simp [frameSlotIndices]⟩ 1) = actualFrameAtom F i := by
  apply F.injective (g i+1)
  rw [actualFrameSlotCoordinates_single,actualFrameAtom_encode]

def middleSlotIndices (g : A → ℤ) (n : ℕ) (s : ℤ) : Set (FreeMonoid A) :=
  exactLengthIndices A n ∩ {w | degree g (FreeMonoid.toList w)=s}

private def middleSlotsSupported (D : RawDG k g) (n : ℕ) (s : ℤ) :
    (actualMiddleComplex D n).X s ≃ₗ[k] ↥(Finsupp.supported k k (middleSlotIndices g n s)) where
  toFun x := ⟨x.val,(Finsupp.mem_supported k _).mpr fun _ hi =>
    ⟨(Finsupp.mem_supported k _).mp x.property.1 hi,
      (Finsupp.mem_supported k _).mp x.property.2 hi⟩⟩
  invFun x := ⟨x.val,⟨
    (Finsupp.mem_supported k _).mpr fun _ hi => ((Finsupp.mem_supported k _).mp x.property hi).1,
    (Finsupp.mem_supported k _).mpr fun _ hi => ((Finsupp.mem_supported k _).mp x.property hi).2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def actualMiddleSlotCoordinates (D : RawDG k g) (n : ℕ) (s : ℤ) :
    (actualMiddleComplex D n).X s ≃ₗ[k] (↥(middleSlotIndices g n s) →₀ k) :=
  (middleSlotsSupported D n s).trans (Finsupp.supportedEquivFinsupp (R:=k) (middleSlotIndices g n s))

theorem actualMiddleSlotCoordinates_single (n : ℕ) (s : ℤ) (i : middleSlotIndices g n s) :
    ((actualMiddleSlotCoordinates D n s).symm (Finsupp.single i 1)).val =
      word (k:=k) (FreeMonoid.toList i.val) :=
  Finsupp.supportedEquivFinsupp_symm_single (R:=k) _ i 1

theorem actualMiddleSlotCoordinates_word (n : ℕ) (w : List A) (hw : w.length=n) :
    (actualMiddleSlotCoordinates D n (degree g w)).symm
      (Finsupp.single ⟨FreeMonoid.ofList w,⟨hw,rfl⟩⟩ 1) = actualMiddleWord D n w hw := by
  apply Subtype.ext
  exact (actualMiddleSlotCoordinates_single (D:=D) n (degree g w)
    ⟨FreeMonoid.ofList w,⟨hw,rfl⟩⟩).trans (actualMiddleWord_val D n w hw).symm

private theorem homogeneousSlot_ext {J U T : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup T] [Module k T]
    (E : U ≃ₗ[k] (J →₀ k)) {L R : U →ₗ[k] T}
    (h : ∀ i : J, L (E.symm (Finsupp.single i 1)) = R (E.symm (Finsupp.single i 1))) : L=R := by
  have h' : L.comp E.symm.toLinearMap = R.comp E.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i r
    have he : (Finsupp.single i r : J →₀ k) = r • Finsupp.single i 1 := by
      classical
      ext j
      by_cases hj : j=i <;> simp [hj]
    rw [he,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply]
    exact congrArg (fun z : T => r • z) (h i)
  apply LinearMap.ext
  intro x
  calc
    L x = L (E.symm (E x)) := congrArg L (E.symm_apply_apply x).symm
    _ = R (E.symm (E x)) := LinearMap.congr_fun h' (E x)
    _ = R x := congrArg R (E.symm_apply_apply x)

theorem actualHomogeneousSlots_ext (n : ℕ) (r s t : ℤ) {T : Type*} [AddCommGroup T] [Module k T]
    {L R : B.c.X r →ₗ[k] (actualMiddleComplex D n).X s →ₗ[k] B.c.X t →ₗ[k] T}
    (h : ∀ (i : frameSlotIndices g r) (j : middleSlotIndices g n s) (l : frameSlotIndices g t),
      L ((actualFrameSlotCoordinates F r).symm (Finsupp.single i 1))
        ((actualMiddleSlotCoordinates D n s).symm (Finsupp.single j 1))
        ((actualFrameSlotCoordinates F t).symm (Finsupp.single l 1)) =
      R ((actualFrameSlotCoordinates F r).symm (Finsupp.single i 1))
        ((actualMiddleSlotCoordinates D n s).symm (Finsupp.single j 1))
        ((actualFrameSlotCoordinates F t).symm (Finsupp.single l 1))) : L=R := by
  apply homogeneousSlot_ext (actualFrameSlotCoordinates F r)
  intro i
  apply homogeneousSlot_ext (actualMiddleSlotCoordinates D n s)
  intro j
  exact homogeneousSlot_ext (actualFrameSlotCoordinates F t) (h i j)

#print axioms actualFrameSlotCoordinates_atom
#print axioms actualMiddleSlotCoordinates_word
#print axioms actualHomogeneousSlots_ext
end HigherReconstruction.Characteristic.DiagonalBar
