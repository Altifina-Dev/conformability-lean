import Conformability.PhysicalShoreLabeling
import Conformability.OrdinaryReserve
import Conformability.ExceptionalCutFinish
import Conformability.DisjointPaletteColorings
import Conformability.NoCenterTotal

/-! The two proper ordinary shore colorings for the full §6 signed preparation. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical
open private color_edge_cap from Conformability.NoCenterTotal

variable {V L : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem assign_signed_shore (A U S : Finset V) (D r t g heavy k E : ℕ)
    (F : Finset (Sym2 (Vertex G D))) (f : (part (graph G A U D) F).lineGraph.Coloring (Fin r))
    (owners : U ↪ L) (tag : Fin r ↪ L) (m : Fin r → ℤ)
    (cap : ∀ v, G.degree v ≤ D) (best : ∀ T, edgeCutSize G T ≤ edgeCutSize G A)
    (side : S ⊆ A ∨ S ⊆ Aᶜ) (outside : Disjoint S U) (half : 2*t ≤ D)
    (high : ∀ u ∈ U, t < D-(crossNeighbors G A u).card) (low : ∀ v ∉ U, D-(crossNeighbors G A v).card ≤ t)
    (total : ∑ i,m i=S.card) (sign : ∀ i, 0 ≤ m i) (spread : ∀ i j,m i ≤ m j+2)
    (pos : 0 < r) (two : 2 ≤ k) (mean : S.card ≤ r*(k-2)) (edges : ∀ i, (colorClass f i).card ≤ E)
    (budget : Fintype.card V*D < (g+1)*(heavy+1)+2*edgeCutSize G A)
    (choices : D-t+heavy+2*E+U.card*k+k*g ≤ S.card)
    (room : U.card*k+(t+U.card)*k+2*E+2*t*k < S.card) :
    ∃ c : (onShore G S).Coloring (Fin r), (∀ i, ((univ.filter (fun v => c v=i)).card:ℤ)=m i) ∧
      (∀ v, c v ∈ missingColors _ f (Sum.inl v.val)) ∧
      ∀ (u : U) (v : S), G.Adj u.val v.val → tag (c v) ≠ owners u := by
  let n (i : Fin r) := (m i).toNat
  have eq (i : Fin r) : (n i:ℤ)=m i := Int.toNat_of_nonneg (sign i)
  have size : ∑ i,n i=S.card := by
    exact_mod_cast (show ∑ i,(n i:ℤ)=S.card by simpa only [eq] using total)
  have sp (i j) : n i ≤ n j+2 := by have := eq i; have := eq j; have := spread i j; omega
  obtain ⟨col,count,safe,special⟩ := color_physical_shore G A U S D r t g heavy k E F f owners tag n
    cap best side outside half high (fun v hv => low v (fun h => Finset.disjoint_left.mp outside hv h))
    size (magnitude_bound n S.card k pos size sp mean two) edges budget choices room
  exact ⟨col,fun i => (congrArg (fun x : ℕ => (x:ℤ)) (count i)).trans (eq i),safe,special⟩

omit [Fintype V] in
/-- Deleting the reserved positions on either shore subtracts exactly the
reserved quota, even in the presence of original exceptional vertices. -/
theorem shore_after_reserve (S U Z : Finset V) : (S \ (U ∪ Z)).card + ((S \ U) ∩ Z).card=(S \ U).card := by
  have eq : S \ (U ∪ Z)=(S \ U) \ Z := by ext v; simp [not_or,and_assoc]
  rw [eq,card_sdiff_add_card_inter]

noncomputable abbrev assignedCenterLabels (A U : Finset V) (D j p : ℕ) (prep : Preparation G A U D j p) :
    U ↪ Fin j ⊕ Fin (D+1-j) :=
  centerLabels G A U D (join_edge_colors _ prep.edges prep.first.coloring prep.second.coloring)

structure AssignedShoreLabels (A U : Finset V) (D j p : ℕ) (prep : Preparation G A U D j p)
    (res : OrdinaryReserve G A U D j p prep) where
  left : (onShore G (Aᶜ \ (U ∪ res.positions))).Coloring (Fin j)
  right : (onShore G (A \ (U ∪ res.positions))).Coloring (Fin (D+1-j))
  leftCount : ∀ i, ((univ.filter (fun v => left v=i)).card:ℤ) =
    -demand prep.first.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i
  rightCount : ∀ i, ((univ.filter (fun v => right v=i)).card:ℤ) =
    demand prep.second.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i
  leftSafe : ∀ v, left v ∈ missingColors _ prep.first.coloring (Sum.inl v.val)
  rightSafe : ∀ v, right v ∈ missingColors _ prep.second.coloring (Sum.inl v.val)
  leftOwner : ∀ (u : U) v, G.Adj u.val v.val → Sum.inl (left v) ≠ assignedCenterLabels G A U D j p prep u
  rightOwner : ∀ (u : U) v, G.Adj u.val v.val → Sum.inr (right v) ≠ assignedCenterLabels G A U D j p prep u

theorem assign_prepared_shores (A U : Finset V) (D j p t g heavy k E : ℕ)
    (prep : Preparation G A U D j p) (res : OrdinaryReserve G A U D j p prep)
    (cap : ∀ v, G.degree v ≤ D) (best : ∀ T, edgeCutSize G T ≤ edgeCutSize G A)
    (half : 2*t ≤ D) (high : ∀ u ∈ U, t < D-(crossNeighbors G A u).card)
    (low : ∀ v ∉ U, D-(crossNeighbors G A v).card ≤ t)
    (first : 0 < j) (second : 0 < D+1-j) (two : 2 ≤ k)
    (mean : max (A \ U).card (Aᶜ \ U).card ≤ min j (D+1-j)*(k-2))
    (edges₁ : (graph G A U D).edgeFinset.card+3*j ≤ j*E)
    (edges₂ : (graph G A U D).edgeFinset.card+3*(D+1-j) ≤ (D+1-j)*E)
    (budget : Fintype.card V*D < (g+1)*(heavy+1)+2*edgeCutSize G A)
    (choices : D-t+heavy+2*E+U.card*k+k*g+p ≤ min (A \ U).card (Aᶜ \ U).card)
    (room : U.card*k+(t+U.card)*k+2*E+2*t*k+p < min (A \ U).card (Aᶜ \ U).card) :
    Nonempty (AssignedShoreLabels G A U D j p prep res) := by
  let S := Aᶜ \ (U ∪ res.positions)
  let T := A \ (U ∪ res.positions)
  let owners := assignedCenterLabels G A U D j p prep
  have l := shore_after_reserve Aᶜ U res.positions
  have r := shore_after_reserve A U res.positions
  rw [res.rightSize] at l
  rw [res.leftSize] at r
  change S.card+p=(Aᶜ \ U).card at l
  change T.card+p=(A \ U).card at r
  have separate (X : Finset V) : Disjoint (X \ (U ∪ res.positions)) U :=
    Finset.disjoint_left.mpr fun _ h hU => (mem_sdiff.mp h).2 (mem_union_left _ hU)
  have ml := Nat.mul_le_mul_right (k-2) (min_le_left j (D+1-j))
  have mr := Nat.mul_le_mul_right (k-2) (min_le_right j (D+1-j))
  obtain ⟨a,ac,as',ao⟩ := assign_signed_shore G A U S D j t g heavy k E prep.edges prep.first.coloring
    owners Function.Embedding.inl (fun i => -demand prep.first.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i)
    cap best (Or.inr sdiff_subset) (separate Aᶜ) half high low (by rw [sum_neg_distrib,prep.firstSum]; omega)
    (fun i => neg_nonneg.mpr (prep.firstSign i)) (fun i h => by have := (abs_le.mp (prep.first.spread h i)).2; omega)
    first two (by omega) (color_edge_cap _ _ prep.first E first edges₁) budget (by omega) (by omega)
  obtain ⟨b,bc,bs,bo⟩ := assign_signed_shore G A U T D (D+1-j) t g heavy k E _ prep.second.coloring
    owners Function.Embedding.inr (demand prep.second.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)))
    cap best (Or.inl sdiff_subset) (separate A) half high low (by rw [prep.secondSum]; omega)
    prep.secondSign (fun i h => by have := (abs_le.mp (prep.second.spread i h)).2; omega)
    second two (by omega) (color_edge_cap _ _ prep.second E second edges₂) budget (by omega) (by omega)
  exact ⟨⟨a,b,ac,bc,as',bs,ao,bo⟩⟩

end Conformability.BipartiteAuxiliary
