import HigherReconstruction.HHBarCharBiActualTopEnvelopeUniqueness
import HigherReconstruction.HHBarCharBiActualHomogeneousSlotsExt
import HigherReconstruction.HHBarCharBiActualNormalizedSlotLinear

/-! The raw Finsupp extension on a full homogeneous cell of the same
original top envelope, read in its normalized outside coordinates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalTensor DiagonalOrdinary
  DiagonalWeights FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k]

private def slotPrePost {X Y U V : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (j : X →ₗ[k] Y) (l : U →ₗ[k] V) : (Y →ₗ[k] U) →ₗ[k] (X →ₗ[k] V) where
  toFun a := l.comp (a.comp j)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change l ((a+b) (j x)) = l (a (j x))+l (b (j x))
    rw [LinearMap.add_apply,map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    change l ((c • a) (j x)) = c • l (a (j x))
    rw [LinearMap.smul_apply,map_smul]

private def flipMiddleSlot {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] :
    (X →ₗ[k] Y →ₗ[k] Z) →ₗ[k] Y →ₗ[k] X →ₗ[k] Z where
  toFun a := a.flip
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

private def readCellSlots {C A X Y U V : Type*}
    [AddCommGroup C] [Module k C] [AddCommGroup A] [Module k A]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (P : C →ₗ[k] A →ₗ[k] Y →ₗ[k] U) (j : X →ₗ[k] Y) (l : U →ₗ[k] V) :
    C →ₗ[k] X →ₗ[k] A →ₗ[k] V :=
  flipMiddleSlot.comp (P.compr₂ (slotPrePost j l))

variable {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q))

private def actualSourceCellSlots (n : ℕ) {r s t q : ℤ} (e : s+t+r=q) :
    B.c.X t →ₗ[k] B.c.X r →ₗ[k] (actualTopLengthComplex D n).X s →ₗ[k]
      (actualTopLengthComplex D n).X q :=
  koszulSign k (r*(s+t)) •
    ((DiagonalTensor.pure B.c B.c (⟨t,r,rfl⟩ : Place (t+r))).compr₂
      (actualTopEnvelopeAct F α hi n (by omega)))

def actualHomogeneousSourceCell (n : ℕ) {r s t q : ℤ} (e : s+t+r=q)
    (a : B.c.X r) (w : (actualMiddleComplex D n).X s) (c : B.c.X t) :
    (actualTopLengthComplex D n).X q :=
  actualSourceCellSlots F α hi n e c a (frameActualMiddleAt D F.unit n s w)

private theorem actualHomogeneousSourceCell_apply (n : ℕ) {r s t q : ℤ} (e : s+t+r=q)
    (a : B.c.X r) (w : (actualMiddleComplex D n).X s) (c : B.c.X t) :
    actualHomogeneousSourceCell F α hi n e a w c =
      koszulSign k (r*(s+t)) • actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
        (DiagonalTensor.pure B.c B.c (⟨t,r,rfl⟩ : Place (t+r)) c a)
        (frameActualMiddleAt D F.unit n s w) := rfl

theorem actualHomogeneousSourceCell_atoms (n : ℕ) (a c : A) (w : List A) (hw : w.length=n) :
    actualHomogeneousSourceCell F α hi n
        (show degree g w+(g c+1)+(g a+1)=(g a+1)+degree g w+(g c+1) by omega)
        (actualFrameAtom F a) (actualMiddleWord D n w hw) (actualFrameAtom F c) =
      actualNormalizedAtomTopCell D n a c w hw := by
  have h := actualNormalizedAtomTopCell_action F α hi n a c w hw
  let j := (g a+1)*(degree g w+(g c+1))
  have hs : koszulSign k j * koszulSign k j=1 := by unfold koszulSign; split <;> simp
  rw [actualHomogeneousSourceCell_apply,h,twist_as_sign (k:=k),smul_smul,hs,one_smul]

variable (N : ModuleR (enveloped α hi).source)

theorem extendActualMiddleEnvelope_homogeneousCell (n : ℕ) (p : ℤ) {r s t q : ℤ}
    (e : s+t+r=q)
    (f : ∀ j : ℤ, (actualMiddleComplex D n).X j →ₗ[k] (N.c ()).X (p+j))
    (a : B.c.X r) (w : (actualMiddleComplex D n).X s) (c : B.c.X t) :
    extendActualMiddleEnvelope F N n p q f (actualHomogeneousSourceCell F α hi n e a w c) =
      actualNormalizedSlotValue N p e (rfl : t+r=t+r) (f s w) c a := by
  let L := readCellSlots (actualSourceCellSlots F α hi n e)
    (frameActualMiddleAt D F.unit n s) (extendActualMiddleEnvelope F N n p q f)
  let R := readCellSlots (actualNormalizedSlotLinear N p e (rfl : t+r=t+r)) (f s) LinearMap.id
  have hL (a' : B.c.X r) (w' : (actualMiddleComplex D n).X s) (c' : B.c.X t) :
      L c' w' a' = extendActualMiddleEnvelope F N n p q f
        (actualHomogeneousSourceCell F α hi n e a' w' c') := rfl
  have hR (a' : B.c.X r) (w' : (actualMiddleComplex D n).X s) (c' : B.c.X t) :
      R c' w' a' = actualNormalizedSlotValue N p e (rfl : t+r=t+r) (f s w') c' a' :=
    actualNormalizedSlotLinear_apply N p e rfl (f s w') c' a'
  have hLR : L=R := by
    apply actualHomogeneousSlots_ext F n t s r
    intro i j l
    rw [hL,hR]
    rcases i with ⟨c₀,hc⟩
    rcases l with ⟨a₀,ha⟩
    rcases j with ⟨j,hj⟩
    let w₀ := FreeMonoid.toList j
    have hn : w₀.length=n := hj.1
    have hs : degree g w₀=s := hj.2
    have hr : g a₀+1=r := by change g a₀=r-1 at ha; omega
    have ht : g c₀+1=t := by change g c₀=t-1 at hc; omega
    subst r
    subst s
    subst t
    obtain ⟨rfl⟩ : (g a₀+1)+degree g w₀+(g c₀+1)=q := by omega
    have hm : (actualMiddleSlotCoordinates D n (degree g w₀)).symm
        (Finsupp.single (⟨j,hj⟩ : middleSlotIndices g n (degree g w₀)) 1) =
      actualMiddleWord D n w₀ hn := actualMiddleSlotCoordinates_word (D:=D) n w₀ hn
    simp only [actualFrameSlotCoordinates_atom,hm]
    rw [actualHomogeneousSourceCell_atoms]
    exact extendActualMiddleEnvelope_normalizedAtoms F N n p f a₀ c₀ w₀ hn
  exact (hL a w c).symm.trans
    ((congrArg (fun V => V c w a) hLR).trans (hR a w c))

#print axioms actualHomogeneousSourceCell_atoms
#print axioms extendActualMiddleEnvelope_homogeneousCell
end HigherReconstruction.Characteristic.DiagonalBar
