import Conformability.RemainingBoundaryRequests
import Conformability.CrossingBoundaryCounts

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [dc : DecidableEq C] {G : SimpleGraph V}

omit [Fintype V] in
private theorem other_endpoint {e : G.edgeSet} {v u w : V} (vu : v≠u) (wu : w≠u)
    (ve : v∈e.val) (we : w∈e.val) (ue : u∈e.val) : v=w := by
  have eq := ((Sym2.mem_and_mem_iff vu).mp ⟨ve,ue⟩).symm.trans ((Sym2.mem_and_mem_iff wu).mp ⟨we,ue⟩)
  exact (Sym2.eq_iff.mp eq).elim And.left (fun h => (vu h.1).elim)

/-- A color seen at core endpoints on the stars can be charged injectively
to their distinct exceptional centers, even after the paths are flipped. -/
theorem core_star_loss (Q : PartialTotalColoring G C) (A T : Finset V) (dis : Disjoint A T) (i : C) :
    (A.filter (fun v => ∃ (e : G.edgeSet), ∃ u∈T, v∈e.val ∧ u∈e.val ∧ Q.edge e=some i)).card≤T.card := by
  classical
  let L := A.filter (fun v => ∃ (e : G.edgeSet), ∃ u∈T, v∈e.val ∧ u∈e.val ∧ Q.edge e=some i)
  have pick (w : L) := (mem_filter.mp w.property).2
  choose edge c inT left right painted using pick
  let f (w : L) : T := ⟨c w,inT w⟩
  have inj : Function.Injective f := by
    intro w z same
    have eq : c w=c z := congrArg Subtype.val same
    have e := Q.proper (edge w) (edge z) (c w) i (right w) (eq ▸ right z) (painted w) (painted z)
    apply Subtype.ext
    have away (v : L) : v.val≠c w := fun h =>
      Finset.disjoint_left.mp dis (mem_filter.mp v.property).1 (h ▸ inT w)
    exact other_endpoint (away w) (away z) (left w) (e ▸ left z) (right w)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- The palette losses after switching depend only on the colors of the
actual direct edges and the number of exceptional centers. This remains
valid for any sequence of proper star colorings. -/
theorem final_core_omission_bound (Q : PartialTotalColoring G C) (P : V → Finset C)
    (W T : Finset V) (dis : Disjoint W T) (S : Finset G.edgeSet) (f : S → C)
    (i : C) (b d : ℕ) (old : (W.filter (fun v => i∉P v)).card≤b)
    (count : (univ.filter (fun e => f e=i)).card≤d)
    (avoid : ∀ v∈W, ∀ j∈P v, Q.vertex v≠j)
    (located : ∀ v∈W, ∀ e : G.edgeSet, v∈e.val → Q.edge e=some i →
      (∃ h : e∈S, f ⟨e,h⟩=i) ∨ ∃ u∈T, u∈e.val) :
    (W.filter (fun v => i∉afterBoundary P Q v)).card≤b+2*d+T.card := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let L := W.filter (fun v => i∉P v)
  let F := univ.filter (fun v => ∃ e : S, v∈e.val.val ∧ f e=i)
  let H := W.filter (fun v => ∃ (e : G.edgeSet), ∃ u∈T, v∈e.val ∧ u∈e.val ∧ Q.edge e=some i)
  have sub : W.filter (fun v => i∉afterBoundary P Q v)⊆(L∪F)∪H := by
    intro v hv
    obtain ⟨vw,no⟩ := mem_filter.mp hv
    by_cases vi : i∈P v
    · have failed : ¬Q.Free v i := fun free => no (mem_filter.mpr ⟨vi,free⟩)
      have existsE : ∃ e : G.edgeSet, v∈e.val ∧ Q.edge e=some i := by
        by_contra miss
        exact failed ⟨avoid v vw i vi,fun e ve eq => miss ⟨e,ve,eq⟩⟩
      obtain ⟨e,ve,eq⟩ := existsE
      rcases located v vw e ve eq with ⟨he,h⟩|⟨u,ut,ue⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨e,he⟩,ve,h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨vw,e,u,ut,ve,ue,eq⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨vw,vi⟩))
  have fl : F.card≤2*d := vertices_using_color S f i d count
  have hl : H.card≤T.card := core_star_loss Q W T dis i
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add old fl)) hl))
end Conformability.CrossingSelection
