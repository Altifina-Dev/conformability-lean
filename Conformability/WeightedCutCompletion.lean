import Conformability.WeightedCutPathTree
import Conformability.WeightedCutScale
import Conformability.CommonTwoCoreCompletion
import Conformability.FixedPaletteCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Finish Section 4.2 on the actual graph remaining after the high-to-high
edges. The weighted count concerns the forbidden labels at every path vertex. -/
theorem weighted_cut_completion :
    ∃ k : ℕ, 10000≤k ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] {D a : ℕ}, N≤D → 100*a≤D/(k*k) → ∀ A B Y Z : Finset V,
      Disjoint A B → Disjoint (A∪B) Y → A∪B∪Y=univ → Y.card≤a → Z.card≤a →
      D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∈A, (H.neighborFinset v∩B).card≤a) → (∀ v∈B, (H.neighborFinset v∩A).card≤a) →
      (∀ v : A, D≤(H.induce (A : Set _)).degree v+a) → (∀ v : B, D≤(H.induce (B : Set _)).degree v+a) →
      (∀ v∈A∪B, v∉Z) → (∀ x∈Z, ∀ y∈Z, ¬H.Adj x y) →
      ∀ (P : V → Finset (Fin (D+1))) (c : H.Coloring (Fin (D+1))),
      (∀ v, c v∉P v) → (∀ v, (P v).card=H.degree v) → (∀ i, Even ((univ.filter (fun v => i∈P v)).card)) →
      (∀ v∉Z, (P v)ᶜ.card≤1+D/k) → (∀ v, (P v)ᶜ.card≤1+D/2+Z.card) →
      (∀ i, ((A∪B).filter (fun v => i∉P v)).card≤6+8*a) →
      ∀ routes : Fin D → MarkedCrossing H A B,
      (∀ i j e, (routes i).path.Uses e → (routes j).path.Uses e → i=j) →
      (∀ v, cutPathLoad (fun i => (routes i).path) v≤D/k) →
      (∀ i v, (routes i).path.Touches v → (P v)ᶜ.card≤1+2*a) →
      (∀ l, (D/2)*(∑ v∈univ.filter (fun v => l∉P v),cutPathLoad (fun i => (routes i).path) v)≤
        4*(D/2)*(D/k)+2*(6*a*D)) → Nonempty (ListEdgeColoring H P) := by
  obtain ⟨ε,pos,N₀,complete⟩ := common_two_core_completion
  obtain ⟨k,large,N,scales⟩ := two_core_finish_scale ε pos (max N₀ 1)
  refine ⟨k,large,max N (100*k*k),?_⟩
  intro V _ dv H _ D a big tiny A B Y Z ab wy cover ys zs la ua lb ub left right da db clean ind P c avoid rows
    even rowLow rowHigh column routes dis load point weight
  classical
  have standard : dv=Classical.decEq V := Subsingleton.elim _ _
  subst dv
  let h := D/k
  let b := 2*h+10
  have scale := scales D ((le_max_left ..).trans big) a tiny
  change 0<b ∧ 100*b≤D+1 ∧ a≤b ∧ _ ∧ 1+h+k≤b ∧ 5*a+10+k≤b ∧ _ at scale
  obtain ⟨bp,room,abound,_,rbound,_,mass⟩ := scale
  have num := weighted_cut_scale (k:=k) (D:=D) (a:=a) (e:=0) (m:=2*D) (x:=0) (z:=0)
    large ((le_max_right ..).trans big) tiny (by omega) (by omega) (by omega) (by omega)
  obtain ⟨light,_,size,rscale,fscale,_,_,_,budget⟩ := num
  obtain ⟨R,Rload⟩ := weighted_cut_path_tree routes P dis h (1+2*a) size rscale fscale load point (fun i => budget _ (weight i))
  obtain ⟨T,dec,L,cross,conn,degs,loads,_,allowed,unique,separate⟩ := fixed_palette_crossings R h Rload
  have hl : 100*a≤h := tiny.trans (Nat.div_le_div_left (Nat.le_mul_of_pos_right k (by omega)) (by omega))
  have min (W : Finset V) (m₁ : D≤W.card+a) (m₂ : W.card≤D+a)
      (deg : ∀ v : W, D≤(H.induce (W : Set V)).degree v+a) :
      3*W.card≤4*(H.induce (W : Set V)).minDegree := by
    have := (mass _ m₁ m₂).1
    let inst : Nonempty (W : Set V) := by
      obtain ⟨v,hv⟩ := card_pos.mp (show 0<W.card by omega)
      exact ⟨⟨v,hv⟩⟩
    obtain ⟨v,hv⟩ := (H.induce (W : Set V)).exists_minimal_degree_vertex
    rw [hv]
    apply (mass _ m₁ m₂).2.2
    have := deg v
    omega
  apply complete H c P A B Y Z ab wy cover T L conn cross b bp room (ys.trans abound) (by omega)
    (fun v hv => (left v hv).trans abound) (fun v hv => (right v hv).trans abound)
    (fun v => (loads v).trans (by dsimp [b];omega)) degs allowed (fun v i h eq => avoid v (eq ▸ h))
    unique separate ind (fun v hv => (rowLow _ (clean _ hv)).trans (by omega))
    (fun v _ hv => (rowLow _ hv).trans (by omega)) (fun v _ => (rowHigh v).trans (by dsimp [b];omega))
    (fun i => (column i).trans (by dsimp [b];omega)) rows even
    (mass _ la ua).2.1 (mass _ lb ub).2.1 ((le_max_left ..).trans (mass _ la ua).1)
    ((le_max_left ..).trans (mass _ lb ub).1) (min A la ua da) (min B lb ub db)

end Conformability.CrossingSelection
