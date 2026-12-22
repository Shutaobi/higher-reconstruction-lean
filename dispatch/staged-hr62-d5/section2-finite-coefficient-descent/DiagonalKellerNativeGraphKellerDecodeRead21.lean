import HigherReconstruction.DiagonalKellerNativeGraphKellerIndex21

/-! Exact read-back of the actual ordered one-P shape index. It is
independent of the separate blocked-or-canonical coverage theorem. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeGraphKellerDecode_right21 {b₀ b : T} (u : NativeHochShape31 T b₀ b) :
    nativeGraphKellerDecode21 b₀ (nativeHochShapeMap31 (right F) u) = some u := by
  induction u with
  | nil => rfl
  | @cons b b' p u ih =>
    change Option.map (fun U : NativeHochShape31 T b₀ b => NativeHochShape31.cons (z:=b') p U)
      (nativeGraphKellerDecode21 b₀ (nativeHochShapeMap31 (right F) u)) = some (.cons (z:=b') p u)
    exact congrArg (Option.map (fun U : NativeHochShape31 T b₀ b => NativeHochShape31.cons (z:=b') p U)) ih

theorem nativeGraphKellerDecode_mixed21 {a a₁ : S} {b₀ b : T}
    (v : NativeHochShape31 S a a₁) (p : ℤ) (u : NativeHochShape31 T b₀ b) :
    nativeGraphKellerDecode21 b₀ (nativeGraphMixedShape21 F v p u) =
      some (⟨a,b,v,p,u⟩ : NativeGraphKellerIndex21 b₀ a₁) := by
  induction v with
  | nil =>
    change Option.map (fun U : NativeHochShape31 T b₀ b =>
      (⟨a,b,.nil a,p,U⟩ : NativeGraphKellerIndex21 b₀ a))
      (nativeGraphKellerDecode21 b₀ (nativeHochShapeMap31 (right F) u)) =
        some (⟨a,b,.nil a,p,u⟩ : NativeGraphKellerIndex21 b₀ a)
    exact congrArg (Option.map (fun U : NativeHochShape31 T b₀ b =>
      (⟨a,b,.nil a,p,U⟩ : NativeGraphKellerIndex21 b₀ a))) (nativeGraphKellerDecode_right21 F u)
  | @cons c a₁ q v ih =>
    change Option.map (nativeGraphKellerIndexPrepend21 a₁ q)
      (nativeGraphKellerDecode21 b₀ (nativeGraphMixedShape21 F v p u)) =
      some (⟨a,b,.cons (z:=a₁) q v,p,u⟩ : NativeGraphKellerIndex21 b₀ a₁)
    exact congrArg (Option.map (nativeGraphKellerIndexPrepend21 a₁ q)) ih

theorem nativeGraphKellerDecode_indexShape21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁) :
    nativeGraphKellerDecode21 b₀ (nativeGraphKellerIndexShape21 F I) = some I := by
  rcases I with ⟨a,b,v,p,u⟩
  exact nativeGraphKellerDecode_mixed21 F v p u

theorem nativeGraphKellerIndexShape_injective21 (b₀ : T) (a₁ : S) :
    Function.Injective (nativeGraphKellerIndexShape21 F (b₀:=b₀) (a₁:=a₁)) := by
  intro I J h
  exact Option.some.inj ((nativeGraphKellerDecode_indexShape21 F I).symm.trans
    ((congrArg (fun s : NativeHochShape31 (S ⊕ T) (.inr b₀) (.inl a₁) =>
        nativeGraphKellerDecode21 b₀ s) h).trans (nativeGraphKellerDecode_indexShape21 F J)))

#print axioms nativeGraphKellerDecode_right21
#print axioms nativeGraphKellerDecode_mixed21
#print axioms nativeGraphKellerDecode_indexShape21
#print axioms nativeGraphKellerIndexShape_injective21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
