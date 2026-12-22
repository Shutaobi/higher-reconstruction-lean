import HigherReconstruction.DiagonalKellerNativeGraphKellerIndex21
import HigherReconstruction.DiagonalKellerNativeGraphShapeCases21

/-! Coverage at the two actual mixed endpoints. Pure colors are
excluded by those endpoints; the only discarded shape carries the
original forbidden edge. Uniqueness is handled by the decoder. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeGraphKellerShape_cover21 {b₀ : T} {a₁ : S}
    (s : NativeHochShape31 (S ⊕ T) (.inr b₀) (.inl a₁)) :
    NativeGraphBlocked21 s ∨ ∃ I : NativeGraphKellerIndex21 b₀ a₁, nativeGraphKellerIndexShape21 F I=s := by
  cases nativeGraphShapeCase21 F s with
  | blocked h => exact Or.inl h
  | oneP v p u => exact Or.inr ⟨⟨_,_,v,p,u⟩,rfl⟩

#print axioms nativeGraphKellerShape_cover21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
