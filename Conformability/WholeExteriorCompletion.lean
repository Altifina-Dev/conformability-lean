import Conformability.CommonInnerStars
import Conformability.OriginalBoundaryGroups

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {O : Finset (Fin (D+1))}

/-- When every exterior vertex is marked, its internal edges have already
been colored. These colors meet the actual permitted lists on both ends. -/
theorem whole_exterior (p : PhysicalBoundaryData G D A univ O k)
    (c : G.Coloring (Fin (D+1))) (permitted : ∀ v, c v ∉ p.ban v) :
    Nonempty (ListEdgeColoring (exteriorGraph G) (p.outerPalette c)) := by
  classical
  let K := exteriorGraph G
  let H := insideCenters K univ
  have allowed (x y : X) (h : H.Adj x y) : p.outside ⟨s(x,y),h⟩ ∈ p.outerPalette c x := by
    simp only [outerPalette,mem_compl,mem_insert]
    rintro (vtx|used)
    · have hcol : c (.inr x) ∈ shoreIncidences H p.outside x := by
        simp only [shoreIncidences,mem_image,mem_filter,mem_univ,true_and]
        exact ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,vtx⟩
      exact permitted _ (mem_union_right _ hcol)
    · simp only [boundaryIncidences,mem_image,mem_filter,mem_univ,true_and] at used
      obtain ⟨e,he,eq⟩ := used
      exact p.outerAvoid ⟨s(x,y),h⟩ e x he (Sym2.mem_mk_left _ _) eq.symm
  have eq : H = K := by ext x y; exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _,mem_univ _⟩⟩
  exact (congrArg (fun J => Nonempty (ListEdgeColoring J (p.outerPalette c))) eq).mp
    ⟨ListEdgeColoring.ofLineGraph p.outside allowed⟩

/-- All boundary choices, including the exterior coloring, can now be
forgotten except for their residual lists and the means to glue back. -/
theorem small_exterior_residual (p : PhysicalBoundaryData G D A univ O k)
    (I : Finset (Fin (D+1))) (m d a : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (sizeS : Fintype.card S = D+1+m) (sizeI : I.card+m = D+1)
    (inner : ∀ v, D-(shoreGraph G).degree v ≤ d)
    (outer : ∀ v, (crossingAtOuter G v).card ≤ d)
    (hi : ∀ v ∈ A, I.card+A.card ≤ D-(shoreGraph G).degree v)
    (lo : ∀ v ∉ A, D-(shoreGraph G).degree v ≤ a)
    (scarce : 2*k+2*A.card+Fintype.card X ≤ m)
    (attach : I.card+A.card+d+Fintype.card X ≤ D+1)
    (room : (d+A.card+Fintype.card X)+2*a+(2*k+A.card+Fintype.card X)+I.card < D+1)
    (stars : (1+a)+(2+k)+3*A.card+d < D)
    (odd : ∀ i, ((if i ∈ I then 1 else 2) + (if i ∈ O then 1 else 0))%2 = Fintype.card S%2) :
    ∃ (P : ↥Aᶜ → Finset (Fin (D+1))) (vcol : (afterStars (shoreGraph G) A).Coloring (Fin (D+1))),
      (∀ v, vcol v ∉ P v) ∧
      (∀ v, (P v).card = (afterStars (shoreGraph G) A).degree v) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) ∧
      (∀ v, D+1-(P v).card ≤ 1+a+A.card) ∧
      (∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ 2+k+A.card) ∧
      (ListEdgeColoring (afterStars (shoreGraph G) A) P → Nonempty (TotalColoring G (D+1))) := by
  classical
  obtain ⟨c,ok,_,cls⟩ := p.color_small_exterior I m d a cap sizeS sizeI inner outer hi lo scarce attach room
  have parity (i) : ((univ.filter (fun v : S => c (.inl v) = i)).card + (requestClass p.boundary i).card)%2 =
      Fintype.card S%2 := by
    rw [cls]
    have h : (requestClass p.boundary i).card%2 = if i ∈ O then 1 else 0 := by
      by_cases ho : i ∈ O
      · rw [ite_eq_left ho]; exact (p.parity i).mpr ho
      · rw [ite_eq_right ho]; have := mt (p.parity i).mp ho; omega
    have e := odd i
    by_cases hI : i ∈ I <;> by_cases hO : i ∈ O <;> simp only [hI,hO,ite_true,ite_false] at h e ⊢ <;> omega
  obtain ⟨f,rows,cols,miss,bad⟩ := p.finish_common_inner c ok cap parity
    (fun i => (cls i).trans_le (by split <;> decide)) a d inner lo stars
  obtain ⟨g⟩ := p.whole_exterior c ok
  let vcol := Coloring.mk (G := afterStars (shoreGraph G) A) (fun v => c (.inl v.val))
    (fun {_ _} h => c.valid h)
  have omitted (v : ↥Aᶜ) : vcol v ∉ f.free v.val := by
    intro hit
    simp only [ListEdgeColoring.free,innerPalette,boundaryPalette,mem_sdiff,mem_compl,mem_insert,not_or] at hit
    exact hit.1.1 rfl
  refine ⟨fun x => f.free x.val,vcol,omitted,rows,cols,fun x => miss x.val (mem_compl.mp x.property),bad,?_⟩
  intro r
  obtain ⟨s,_⟩ := f.glue_stars r
  exact p.complete c ok s g

end Conformability.PhysicalBoundaryData
