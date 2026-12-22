import HigherReconstruction.PeifferCountExternal
/-! # A homogeneous dg frame exists at every intermediate vertex of a strict path -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge.HomogeneousFrame
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open scoped Classical
universe u w
variable {k : Type u} [Field k] (D : DiagonalDGA.Algebra.{u,w} k)
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 200000


abbrev Labels := Σ n : ℤ, Module.Free.ChooseBasisIndex k (D.c.X n)

def g (i : Labels D) : ℤ := i.1 - 1

def place (n : ℤ) :
    Module.Free.ChooseBasisIndex k (D.c.X n) ≃ {i : Labels D // g D i = n-1} :=
  Equiv.ofBijective (fun a => ⟨⟨n,a⟩,rfl⟩) (by
    constructor
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
    · rintro ⟨⟨m,j⟩,h⟩
      change m-1 = n-1 at h
      have : m = n := by omega
      subst m
      exact ⟨j,rfl⟩)

def frameInv (n : ℤ) : D.c.X n ≃ₗ[k] Fiber k (g D) (n-1) :=
  (Module.Free.chooseBasis k (D.c.X n)).repr.trans
    ((Finsupp.domLCongr (place D n)).trans (Finsupp.supportedEquivFinsupp _).symm)

def code (n : ℤ) : D.c.X n →ₗ[k] Letters k (Labels D) :=
  (Fiber k (g D) (n-1)).subtype.comp (frameInv D n).toLinearMap

theorem code_one (n : ℤ) (i : Module.Free.ChooseBasisIndex k (D.c.X n)) :
    code D n (Module.Free.chooseBasis k (D.c.X n) i) =
      Finsupp.single (Sigma.mk n i : Labels D) 1 := by
  change ((Finsupp.supportedEquivFinsupp (R:=k) {i | g D i = n-1}).symm
    (Finsupp.domLCongr (place D n)
      ((Module.Free.chooseBasis k (D.c.X n)).repr (Module.Free.chooseBasis k (D.c.X n) i)))).val = _
  rw [Module.Basis.repr_self,Finsupp.domLCongr_single,
    Finsupp.supportedEquivFinsupp_symm_single]
  rfl

def entries : List (Labels D) → Letters k (Labels D)
  | [i] => code D (i.1+1) (D.c.d i.1 (Module.Free.chooseBasis k (D.c.X i.1) i.2))
  | [i,j] => code D (i.1+j.1) (koszulSign k (i.1-1) •
      D.m rfl (Module.Free.chooseBasis k (D.c.X i.1) i.2)
        (Module.Free.chooseBasis k (D.c.X j.1) j.2))
  | _ => 0

#print axioms frameInv
#print axioms code_one

end HigherReconstruction.ContactDescent.Small.Bridge.HomogeneousFrame

