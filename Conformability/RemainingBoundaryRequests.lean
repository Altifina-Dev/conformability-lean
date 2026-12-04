import Conformability.ResidualStarPalettes
import Conformability.CrossingPathColoring

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [dc : DecidableEq C] [Nonempty C] {G : SimpleGraph V}

def coloredGraph (Q : PartialTotalColoring G C) : SimpleGraph V where
  Adj x y := ∃ h : G.Adj x y, (Q.edge ⟨s(x,y),h⟩).isSome
  symm := ⟨fun x y h => by
    obtain ⟨adj,col⟩ := h
    exact ⟨adj.symm,by simpa only [Sym2.eq_swap] using col⟩⟩
  loopless := ⟨fun _ h => h.elim (fun a _ => a.ne rfl)⟩

def uncoloredGraph (Q : PartialTotalColoring G C) : SimpleGraph V := G\coloredGraph Q

noncomputable def afterBoundary (P : V → Finset C) (Q : PartialTotalColoring G C) (v : V) :=
  (P v).filter (Q.Free v)

/-- Exact row sizes and global column parity after coloring any subset
of edges from the original degree-sized, even palettes. Requests are
defined by the actual partial coloring on the host. -/
theorem remaining_boundary_requests (Q : PartialTotalColoring G C) (P : V → Finset C)
    (rows : ∀ v, (P v).card=G.degree v) (even : ∀ i, Even ((univ.filter (fun v => i∈P v)).card))
    (avoid : ∀ v i, i∈P v → Q.vertex v≠i)
    (safe : ∀ e v i, Q.edge e=some i → v∈e.val → i∈P v) :
    (∀ v, (afterBoundary P Q v).card=(uncoloredGraph Q).degree v) ∧
      ∀ i, Even ((univ.filter (fun v => i∈afterBoundary P Q v)).card) := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let K := coloredGraph Q
  let E (v w : V) (h : K.Adj v w) : G.edgeSet := ⟨s(v,w),h.choose⟩
  have filled (v w : V) (h : K.Adj v w) : (Q.edge (E v w h)).isSome := h.choose_spec
  let paint (v w : V) := if h : K.Adj v w then (Q.edge (E v w h)).get (filled v w h) else Classical.arbitrary C
  have val (v w : V) (h : K.Adj v w) : Q.edge (E v w h)=some (paint v w) := by
    simp only [paint,dite_eq_left h,Option.some_get]
  have rev (v w : V) (h : K.Adj v w) : E v w h=E w v h.symm := Subtype.ext (Sym2.eq_swap)
  let p : ListEdgeColoring K P := ⟨paint,fun v w => by
    by_cases h : K.Adj v w
    · exact Option.some.inj ((val v w h).symm.trans ((congrArg Q.edge (rev v w h)).trans (val w v h.symm)))
    · simp [paint,h,show ¬K.Adj w v from fun a => h a.symm],fun v w z hw hz same => by
      have eq := Q.proper (E v w hw) (E v z hz) v (paint v w) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        (val v w hw) ((val v z hz).trans (congrArg some same.symm))
      exact Sym2.congr_right.mp (congrArg Subtype.val eq),
    fun v w h => safe (E v w h) v _ (val v w h) (Sym2.mem_mk_left _ _)⟩
  have miss (v : V) : afterBoundary P Q v=p.free v := by
    ext i
    simp only [afterBoundary,ListEdgeColoring.free,mem_filter,mem_sdiff]
    apply and_congr_right
    intro hi
    constructor
    · intro free used
      obtain ⟨w,hw,eq⟩ := mem_image.mp used
      have edge := (K.mem_neighborFinset _ _).mp hw
      exact free.2 (E v w edge) (Sym2.mem_mk_left _ _) ((val _ _ edge).trans (congrArg some eq))
    · intro unused
      refine ⟨avoid _ _ hi,?_⟩
      intro e hv eq
      obtain ⟨w,he⟩ := Sym2.mem_iff_exists.mp hv
      have h : K.Adj v w := ⟨G.mem_edgeSet.mp (he ▸ e.property),by
        have ident : (⟨s(v,w),G.mem_edgeSet.mp (he ▸ e.property)⟩ : G.edgeSet)=e := Subtype.ext he.symm
        rw [ident,eq];rfl⟩
      have ident : E v w h=e := Subtype.ext he.symm
      exact unused (mem_image.mpr ⟨w,(K.mem_neighborFinset _ _).mpr h,Option.some.inj
        ((val _ _ h).symm.trans ((congrArg Q.edge ident).trans eq))⟩)
  constructor
  · intro v
    have eq : (uncoloredGraph Q).neighborFinset v=G.neighborFinset v\K.neighborFinset v := by
      ext w;rw [(uncoloredGraph Q).mem_neighborFinset,mem_sdiff,G.mem_neighborFinset,K.mem_neighborFinset];rfl
    have sub : K.neighborFinset v⊆G.neighborFinset v := fun w hw =>
      (G.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hw).choose
    rw [miss,p.free_card,rows,←(uncoloredGraph Q).card_neighborFinset_eq_degree,eq,card_sdiff_of_subset sub,
      G.card_neighborFinset_eq_degree,K.card_neighborFinset_eq_degree]
  · intro i
    let before := univ.filter (fun v => i∈P v)
    let used := univ.filter (fun v => i∈p.used v)
    have sub : used⊆before := fun v hv => mem_filter.mpr ⟨mem_univ _,p.used_subset v (mem_filter.mp hv).2⟩
    have eq : univ.filter (fun v => i∈afterBoundary P Q v)=before\used := by ext v;simp [before,used,miss,ListEdgeColoring.free]
    have a := even i
    have b := p.even_used i
    change Even before.card at a
    change Even used.card at b
    rw [eq,card_sdiff_of_subset sub,Nat.even_iff]
    rw [Nat.even_iff] at a b
    have := card_le_card sub;omega
end Conformability.CrossingSelection
