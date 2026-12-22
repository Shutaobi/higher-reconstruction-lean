import HigherReconstruction.DiagonalKellerLiteralMixedAPBUpdate21

/-! The actual additive and k-linear structures of the original
three distinct slots, assembled by their existing Fin.cases roster,
not by choosing a replacement family. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (a₀ a₁ : S) (b₀ b₁ : T) (p q d : ℤ)

local notation "E" => literalMixedAPBSlot21 F a₀ a₁ b₀ b₁ p q d

abbrev literalMixedAPBSlotAdd21 (i : Fin 3) : AddCommMonoid (E i) :=
  Fin.cases (motive:=fun i : Fin 3 => AddCommMonoid (E i))
    (inferInstanceAs (AddCommMonoid ((L.hom a₀ a₁).X p)))
    (Fin.cases (motive:=fun j : Fin 2 => AddCommMonoid (E j.succ))
      (inferInstanceAs (AddCommMonoid ((M.hom b₁ (F.obj a₀)).X q)))
      (fun _ : Fin 1 => inferInstanceAs (AddCommMonoid ((M.hom b₀ b₁).X d))))
    i

local notation "SAdd" => literalMixedAPBSlotAdd21 F a₀ a₁ b₀ b₁ p q d

abbrev literalMixedAPBSlotModule21 (i : Fin 3) :
    @Module k (E i) (inferInstance : Semiring k) (SAdd i) :=
  Fin.cases (motive:=fun i : Fin 3 => @Module k (E i) (inferInstance : Semiring k) (SAdd i))
    (inferInstanceAs (Module k ((L.hom a₀ a₁).X p)))
    (Fin.cases (motive:=fun j : Fin 2 => @Module k (E j.succ) (inferInstance : Semiring k) (SAdd j.succ))
      (inferInstanceAs (Module k ((M.hom b₁ (F.obj a₀)).X q)))
      (fun _ : Fin 1 => inferInstanceAs (Module k ((M.hom b₀ b₁).X d))))
    i

#print axioms literalMixedAPBSlotAdd21
#print axioms literalMixedAPBSlotModule21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
