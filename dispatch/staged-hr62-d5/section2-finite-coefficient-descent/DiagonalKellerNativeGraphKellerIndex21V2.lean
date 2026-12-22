import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21

/-! The ordered index of Keller's mixed coefficient on the actual
graph. The decoder (with a universe lift only on the pure B read) traverses a native graph shape from its printed
target toward the fixed B source; the first B→A entry is the original
P_F slot. A forbidden A→B entry is not replaced by a new word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {S : Type w} {T : Type t}

structure NativeGraphKellerIndex21 (b₀ : T) (a₁ : S) where
  cutA : S
  cutB : T
  aPrefix : NativeHochShape31 S cutA a₁
  middleDegree : ℤ
  bSuffix : NativeHochShape31 T b₀ cutB

def nativeGraphKellerIndexPrepend21 {a₁ : S} {b₀ : T} (a₂ : S) (q : ℤ)
    (I : NativeGraphKellerIndex21 b₀ a₁) : NativeGraphKellerIndex21 b₀ a₂ :=
  ⟨I.cutA,I.cutB,.cons (z:=a₂) q I.aPrefix,I.middleDegree,I.bSuffix⟩

def NativeGraphKellerDecodedLabel21 (b₀ : T) : S ⊕ T → Type (max w t)
  | .inl a₁ => NativeGraphKellerIndex21 b₀ a₁
  | .inr b => ULift.{w} (NativeHochShape31 T b₀ b)

private def nativeGraphKellerDecodeStep21 (b₀ : T) (y z : S ⊕ T) (p : ℤ) :
    Option (NativeGraphKellerDecodedLabel21 b₀ y) → Option (NativeGraphKellerDecodedLabel21 b₀ z) :=
  match y,z with
  | .inl _,.inl a' => Option.map (nativeGraphKellerIndexPrepend21 a' p)
  | .inl _,.inr _ => fun _ => none
  | .inr b,.inl a => Option.map (fun u => ⟨a,b,.nil a,p,u.down⟩)
  | .inr _,.inr b' => Option.map (fun u => ULift.up (.cons (z:=b') p u.down))

def nativeGraphKellerDecode21 (b₀ : T) {z : S ⊕ T}
    (s : NativeHochShape31 (S ⊕ T) (.inr b₀) z) :
    Option (NativeGraphKellerDecodedLabel21 b₀ z) :=
  NativeHochShape31.rec
    (motive:=fun z _ => Option (NativeGraphKellerDecodedLabel21 b₀ z))
    (some (ULift.up (.nil b₀))) (fun {y z} p _ ih => nativeGraphKellerDecodeStep21 b₀ y z p ih) s

variable {k : Type u} [Field k]
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

def nativeGraphKellerIndexShape21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁) :
    NativeHochShape31 (S ⊕ T) (.inr b₀) (.inl a₁) :=
  nativeGraphMixedShape21 F I.aPrefix I.middleDegree I.bSuffix

#print axioms NativeGraphKellerIndex21
#print axioms nativeGraphKellerDecode21
#print axioms nativeGraphKellerIndexShape21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
