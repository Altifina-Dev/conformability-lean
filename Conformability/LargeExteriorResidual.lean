import Conformability.PhysicalLargeExterior
import Conformability.CommonInnerStars
import Conformability.FinishLargeExteriorStars

/-! The complete large-exterior preparation from the physical boundary color classes. -/

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical

theorem large_exterior_residual {S X : Type*} [Fintype S] [Fintype X] [Nonempty S]
    {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj] {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}
    (p : PhysicalBoundaryData G D A B O k) (P : Finset (Fin (D+1))) (t : ℕ)
    (cap : ∀ v, G.degree v ≤ D) (size : Fintype.card S = D+1+P.card)
    (inner : ∀ v, 2*(D-(shoreGraph G).degree v) ≤ D) (outer : ∀ v, 2*(crossingAtOuter G v).card ≤ D)
    (lowIn : ∀ v ∉ A, D-(shoreGraph G).degree v ≤ t) (lowOut : ∀ v ∉ B, (crossingAtOuter G v).card ≤ t)
    (few : 4*(A.card+B.card) ≤ D) (ext : Fintype.card X+B.card+2*t ≤ D+1)
    (ratio : 2*(P.card+t+1)*(max P.card (D/2)+k+2*(A.card+B.card)) <
      (Fintype.card S-A.card)*(P.card-A.card))
    (partners : 2*(A.card+B.card)+k ≤ P.card)
    (pairRoom : 2*t+k+A.card+B.card < P.card) (singleRoom : 2*t+k+A.card+B.card+P.card < D+1)
    (stars : (1+t)+(2+k)+3*(A.card+B.card)+D/2 < D)
    (odd : ∀ i, ((if i ∈ P then 2 else 1)+(if i ∈ O then 1 else 0))%2=Fintype.card S%2)
    (γ : ℝ) (pos : 0 < γ) (small : γ < 1) (big : 16/γ^2 ≤ (D+1:ℕ))
    (order : (Fintype.card X:ℝ) ≤ (1-γ)*(D+1:ℕ)) (thin : 2*((1+t+B.card:ℕ):ℝ) ≤ γ*(D+1:ℕ)/100) :
    ∃ (L : ↥Aᶜ → Finset (Fin (D+1))) (vcol : (afterStars (shoreGraph G) A).Coloring (Fin (D+1))),
      (∀ v, vcol v ∉ L v) ∧
      (∀ v, (L v).card = (afterStars (shoreGraph G) A).degree v) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ L v)).card)) ∧
      (∀ v, D+1-(L v).card ≤ 1+t+A.card) ∧
      (∀ i, (univ.filter (fun v => i ∉ L v)).card ≤ 2+k+A.card) ∧
      (ListEdgeColoring (afterStars (shoreGraph G) A) L → Nonempty (TotalColoring G (D+1))) := by
  classical
  obtain ⟨c,ok,inject,cls⟩ := p.color_large_exterior P t cap size inner outer lowIn lowOut few ext ratio partners pairRoom singleRoom
  have parity (i) : ((univ.filter (fun v : S => c (.inl v)=i)).card+(requestClass p.boundary i).card)%2=Fintype.card S%2 := by
    rw [cls]
    have h : (requestClass p.boundary i).card%2 = if i ∈ O then 1 else 0 := by
      by_cases ho : i ∈ O
      · rw [ite_eq_left ho]; exact (p.parity i).mpr ho
      · rw [ite_eq_right ho]; have := mt (p.parity i).mp ho; omega
    have e := odd i
    by_cases hI : i ∈ P <;> by_cases hO : i ∈ O <;> simp only [hI,hO,ite_true,ite_false] at h e ⊢ <;> omega
  obtain ⟨f,rows,cols,miss,bad⟩ := p.finish_common_inner c ok cap parity
    (fun i => (cls i).trans_le (by split <;> decide)) t (D/2) (fun v => by have := inner v; omega) lowIn (by omega)
  obtain ⟨g⟩ := p.finish_large_exterior c ok inject cap t (D/2) (fun v => by have := outer v; omega)
    lowOut (by omega) γ pos small big order thin
  let vcol := Coloring.mk (G := afterStars (shoreGraph G) A) (fun v => c (.inl v.val))
    (fun {_ _} h => c.valid h)
  have omitted (v : ↥Aᶜ) : vcol v ∉ f.free v.val := by
    intro hit
    simp only [ListEdgeColoring.free,innerPalette,boundaryPalette,mem_sdiff,mem_compl,mem_insert,not_or] at hit
    exact hit.1.1 rfl
  refine ⟨fun v => f.free v.val,vcol,omitted,rows,cols,fun x => miss x.val (mem_compl.mp x.property),bad,?_⟩
  intro r
  obtain ⟨s,_⟩ := f.glue_stars r
  exact p.complete c ok s g

end Conformability.PhysicalBoundaryData
