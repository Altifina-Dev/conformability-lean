import Conformability.FullShoreCutTest
import Conformability.EligibleCutCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private missing_inside boundary_of_full_shore from Conformability.FullShoreCutTest

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every missing edge among the exceptional vertices meets a full vertex
when all deficient vertices form a clique. The bound counts both ends
of each missing edge. -/
theorem deficient_clique_cut_loss (D : ℕ) (cap : ∀ v, G.degree v≤D)
    (clique : ∀ x y, x≠y → G.degree x<D → G.degree y<D → G.Adj x y) (Y : Finset V) :
    let F := Y.filter (fun v => G.degree v=D)
    (Y.card+2)*(Y.card+1)≤ShoreCount.links G Y Y+4*Y.card+2+2*F.card*Y.card := by
  classical
  have h := missing_inside G Y cap clique
  dsimp only
  nlinarith only [h]

/-- In a failed cut test, the deficiency on the exceptional set and the
number of missing paths obey the final sharp inequality of Section 4.3. -/
theorem failed_cut_loss (D : ℕ) (cap : ∀ v, G.degree v≤D)
    (clique : ∀ x y, x≠y → G.degree x<D → G.degree y<D → G.Adj x y)
    (order : Fintype.card V+1≤2*D) (A B Y : Finset V)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y) (cover : A∪B∪Y=univ)
    (largeA : 9*D≤10*A.card) (largeB : 9*D≤10*B.card) (few : ShoreCount.links G A B<D)
    (loss : ShoreCount.lost G D A≤D) (full : ∀ v∈B, G.degree v=D) :
    let F := Y.filter (fun v => G.degree v=D)
    A.card≤D ∧ B.card≤D ∧ D+ShoreCount.lost G D Y+2*(D-ShoreCount.links G A B)≤
      ShoreCount.lost G D A+4*Y.card+2+2*F.card*Y.card := by
  classical
  have q : ShoreCount.lost G D B=0 := sum_eq_zero (fun v hv => by rw [full v hv,Nat.sub_self])
  obtain ⟨sa,sb,bd⟩ := ShoreCount.two_shore_degree_count G cap order A B Y ab ay by' cover largeA largeB few loss (by omega)
  have h := deficient_clique_cut_loss G D cap clique Y
  dsimp only at h ⊢
  exact ⟨sa,sb,by omega⟩

/-- If every exceptional vertex has enough available neighbors toward A
and the cap exceeds the deficit, a failed cut test counts the entire
boundary of a full B shore. That boundary contains at least D edges. -/
theorem finish_failed_cut (D ℓ : ℕ) (cap : ∀ v, G.degree v≤D) (A B U : Finset V)
    (ab : Disjoint A B) (au : Disjoint A U) (bu : Disjoint B U) (cover : A∪B∪U=univ)
    (non : 0<B.card) (bound : B.card≤D) (full : ∀ v∈B, G.degree v=D)
    (enoughA : ∀ v∈U, D-ShoreCount.links G A B≤(G.neighborFinset v∩A).card)
    (enoughCap : D-ShoreCount.links G A B≤ℓ) :
    D≤ShoreCount.links G A B+∑ v∈U, min (min (G.neighborFinset v∩A).card (G.neighborFinset v∩B).card) ℓ := by
  classical
  by_contra! failed
  let f (v : V) := min (min (G.neighborFinset v∩A).card (G.neighborFinset v∩B).card) ℓ
  change ShoreCount.links G A B+(∑ v∈U, f v)<D at failed
  have eq (v) (hv : v∈U) : f v=(G.neighborFinset v∩B).card := by
    have single : f v≤∑ x∈U, f x := single_le_sum (fun _ _ => Nat.zero_le _) hv
    have lack : f v<D-ShoreCount.links G A B := by omega
    have lowB : (G.neighborFinset v∩B).card<D-ShoreCount.links G A B := by
      by_contra! h
      exact lack.not_ge (le_min (le_min (enoughA v hv) h) enoughCap)
    simp only [f,min_eq_right (lowB.le.trans (enoughA v hv)),min_eq_left (lowB.le.trans enoughCap)]
  have boundary := boundary_of_full_shore G A B U ab au bu cover cap full non bound
  have observed : (∑ v∈U, f v)=ShoreCount.links G U B := sum_congr rfl eq
  omega
end Conformability.CrossingSelection
