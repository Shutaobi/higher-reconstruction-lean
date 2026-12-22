import HigherReconstruction.DiagonalBRTVStrictConeFunctorShiftQuasi31

/-! Cancel the actual quasi on a fixed target Hom complex, using
the induced original quotient maps in every grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower DiagonalRight
open DiagonalClasses (H cls exacts onH onH_cls onH_bij)
universe u v
variable {k : Type u} [Field k] {A B C : Cochain.{u,v} k}

theorem actualChainOnH_comp31 (f : Chain A B) (g : Chain B C) (n : ℤ) (x : H A n) :
    onH (g.comp f) n x = onH g n (onH f n x) := by
  obtain ⟨z,rfl⟩ := (exacts A n).mkQ_surjective x
  rfl

theorem actualChainQuasi_cancelTarget31 (f : Chain A B) (g : Chain B C)
    (hg : Quasi g) (hgf : Quasi (g.comp f)) : Quasi f := by
  apply Table.quasi_of_bij f
  intro n
  constructor
  · intro x y h
    apply (onH_bij (g.comp f) hgf n).injective
    rw [actualChainOnH_comp31, actualChainOnH_comp31, h]
  · intro y
    obtain ⟨x,hx⟩ := (onH_bij (g.comp f) hgf n).surjective (onH g n y)
    exact ⟨x,(onH_bij g hg n).injective ((actualChainOnH_comp31 f g n x).symm.trans hx)⟩

#print axioms actualChainOnH_comp31
#print axioms actualChainQuasi_cancelTarget31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
