import HigherReconstruction.PaperJoins.Sec042ActualEachIntrinsicVertexNativeModelUniversal
import HigherReconstruction.HHPeriodLocalizationPath

/-! Localization input on an arbitrary actual oriented dg zigzag,
constructed recursively from independent genuine single-vertex
model choices and the named uniform dg laws. Neither pairwise
descent nor a localization span is assumed anywhere. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.Path
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Periodic.Cat.DG
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {k : Type u} [Field k]

/-- Only actual junctions of the fixed given path. This predicate does
not mention any chosen model or any universal-property proof. -/
inductive NativePathJunction42 :
    ∀ {X Y : World.{u,u+1} k}, Path X Y → World.{u,u+1} k → Prop
  | junction {X Y Z : World.{u,u+1} k} (p : Path X Y) (q : Path Y Z) :
      NativePathJunction42 (p.comp q) Y
  | reverse {X Y T : World.{u,u+1} k} {p : Path X Y} :
      NativePathJunction42 p T → NativePathJunction42 p.symm T
  | fromLeft {X Y Z T : World.{u,u+1} k} {p : Path X Y} {q : Path Y Z} :
      NativePathJunction42 p T → NativePathJunction42 (p.comp q) T
  | fromRight {X Y Z T : World.{u,u+1} k} {p : Path X Y} {q : Path Y Z} :
      NativePathJunction42 q T → NativePathJunction42 (p.comp q) T

private theorem actualModelsFromNativeVerticesAux42
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (drPre : Drinfeld34PretriangulationOnActualWord85 k)
    (pub : PublishedPhysicalDGUniversal85 k)
    {X Y : World.{u,u+1} k} (p : Path X Y) :
    ∀ (a : DG.Model X.B) (b : DG.Model Y.B),
      NativeActualIntrinsicVertexRead42 X a → NativeActualIntrinsicVertexRead42 Y b →
      (∀ T, NativePathJunction42 p T → Nonempty (NativeActualIntrinsicVertex42 T)) →
      p.Models a b := by
  induction p with
  | forward t e =>
    intro a b ha hb _
    exact actualPhysicalIntrinsicVertexUniversal42 a b ha hb dr drPre pub
  | symm p ih =>
    intro a b ha hb mid
    exact ih b a hb ha (fun T h => mid T (NativePathJunction42.reverse h))
  | comp p q ih jq =>
    intro a b ha hb mid
    obtain ⟨v⟩ := mid _ (NativePathJunction42.junction p q)
    exact ⟨v.model,
      ih a v.model ha v.read (fun T h => mid T (NativePathJunction42.fromLeft h)),
      jq v.model b v.read hb (fun T h => mid T (NativePathJunction42.fromRight h))⟩

/-- Endpoint models are fixed, and the single chosen model at a junction
is used on both adjacent factors. The arbitrary number and orientations
of the actual dg arrows do not require further assumptions. -/
theorem actualPathModelsFromIndependentNativeVertices42
    {X Y : World.{u,u+1} k} (p : Path X Y)
    (a : DG.Model X.B) (b : DG.Model Y.B)
    (ha : NativeActualIntrinsicVertexRead42 X a)
    (hb : NativeActualIntrinsicVertexRead42 Y b)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (drPre : Drinfeld34PretriangulationOnActualWord85 k)
    (pub : PublishedPhysicalDGUniversal85 k)
    (mid : ∀ T, NativePathJunction42 p T → Nonempty (NativeActualIntrinsicVertex42 T)) :
    p.Models a b :=
  actualModelsFromNativeVerticesAux42 dr drPre pub p a b ha hb mid

/-- Literal chosen native coordinates, on the same actual source and
same chosen Drinfeld/Karoubi models, themselves supply each local read.
The per-world choices concern only the actual junction objects, never
a pair of neighboring vertices or a claimed equivalence after quotient. -/
theorem actualPathModelsFromNamedLiteralVertices42
    {X Y : World.{u,u+1} k} (p : Path X Y)
    (a : DG.Model X.B) (b : DG.Model Y.B)
    (ha : NativeActualIntrinsicVertexRead42 X a)
    (hb : NativeActualIntrinsicVertexRead42 Y b)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (drPre : Drinfeld34PretriangulationOnActualWord85 k)
    (pub : PublishedPhysicalDGUniversal85 k)
    (mid : ∀ T, NativePathJunction42 p T → Nonempty (NativeChosenIntrinsicVertex42 T)) :
    p.Models a b := by
  apply actualPathModelsFromIndependentNativeVertices42 p a b ha hb dr drPre pub
  intro T h
  obtain ⟨v⟩ := mid T h
  exact ⟨v.toActual⟩

#print axioms actualPathModelsFromIndependentNativeVertices42
#print axioms actualPathModelsFromNamedLiteralVertices42
end HigherReconstruction.Periodic.Cat.Path
end
