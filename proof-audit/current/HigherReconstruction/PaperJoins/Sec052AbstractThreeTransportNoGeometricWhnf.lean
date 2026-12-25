import HigherReconstruction.PeifferOrdinaryOrbit
import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare

/-! Pure set-theoretic transport of the actual ordinary-vs-normalized HH³
comparison. No geometric Pack, original MCM side, intrinsic φ reduction,
or canonical Γ quotient is elaborated in this proof. -/
noncomputable section
namespace HigherReconstruction.FixedPhi.Ordinary
open HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
universe u
variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
variable {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {φ : A ≃ₐ[k] B} (t : FixedPhi.Change a b φ)

theorem actualFirstLineThreeEquivIff52 (X : Set a.HH3) (Y : Set b.HH3) :
    transportEquiv t 3 '' ((three a).symm '' X) = (three b).symm '' Y ↔
      t.transportEquiv '' X = Y := by
  let sa : a.HH3 ≃ HH a 3 := (three a).symm.toEquiv
  let sb : b.HH3 ≃ HH b 3 := (three b).symm.toEquiv
  have hs (x : a.HH3) :
      transportEquiv t 3 (sa x) = sb (t.transportEquiv x) := by
    apply (three b).injective
    calc
      three b (transportEquiv t 3 (sa x)) =
          t.transportEquiv (three a (sa x)) := three_natural t (sa x)
      _ = t.transportEquiv x :=
        congrArg t.transportEquiv (LinearEquiv.apply_symm_apply (three a) x)
      _ = three b (sb (t.transportEquiv x)) :=
        (LinearEquiv.apply_symm_apply (three b) (t.transportEquiv x)).symm
  exact actualMarkedImageIff53 sa sb t.transportEquiv (transportEquiv t 3) hs X Y

theorem actualFirstLineFullReadIff52
    {U V : Type*} (i : HH a 3 ≃ U) (j : HH b 3 ≃ V)
    (X : Set a.HH3) (Y : Set b.HH3) :
    ((i.symm.trans (transportEquiv t 3)).trans j) ''
      (i '' ((three a).symm '' X)) = j '' ((three b).symm '' Y) ↔
      t.transportEquiv '' X = Y := by
  let e := transportEquiv t 3
  let h := (i.symm.trans e).trans j
  exact (actualMarkedImageIff53 i j e h
    (fun x => congrArg (fun w => j (e w)) (i.symm_apply_apply x))
    ((three a).symm '' X) ((three b).symm '' Y)).trans
      (actualFirstLineThreeEquivIff52 t X Y)

#print axioms actualFirstLineThreeEquivIff52
#print axioms actualFirstLineFullReadIff52
end HigherReconstruction.FixedPhi.Ordinary
end
