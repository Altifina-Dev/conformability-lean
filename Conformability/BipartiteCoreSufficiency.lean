import Conformability.BipartiteEndpoint
import Conformability.SmallCutRequestSizes
import Conformability.SmallCutCrossAssembly
import Conformability.MaximumCompleteCut

/-! Theorem 2.6 of the supplied 3 December 2026 manuscript. -/

namespace Conformability

open Finset SimpleGraph BipartiteAuxiliary
open scoped Classical

/-- Every sufficiently large graph of order at most 2Δ−1 with a cut of size
at least (1−η)Δ² admits a total (Δ+1)-coloring if each even-order Δ-regular
connected component is conformable. -/
theorem bipartite_core_sufficiency : BipartiteCore := by
  obtain ⟨η,pos,N,reduce⟩ := bipartite_core_endpoint_reduction
  refine ⟨η,pos,N,?_⟩
  intro n many G _ D size given conform
  have cap (v : Fin n) : G.degree v ≤ D := G.degree_le_maxDegree v
  rcases reduce G D (by simpa using many) cap (by simpa using size) given conform with done|⟨_,A,m,_,left,right,missing,small⟩
  · exact done
  by_cases zero : m=0
  · apply MatchingShore.extremal_cut_total_coloring G (by simpa using size) (by change 2 ≤ D; omega) A
    change D*(D-1) ≤ edgeCutSize G A
    simpa only [zero,Nat.add_zero,left,show Aᶜ.card=D-1 by omega] using missing.symm.le
  obtain ⟨p⟩ := small_families G A D m cap left right missing (by omega) small
  obtain ⟨f,safe,distinct⟩ := p.match cap left missing small
  obtain ⟨tab,extra,row,col,requests,avoid⟩ := small_last_table G A D m p cap left right missing small f safe distinct
  have full := small_twin_properties G A D m p cap left missing
  exact finish_small_cut_table G A D m p (by omega) f safe distinct tab extra row col requests avoid
    (fun y => (full y).2) (fun y => (full y).1)

end Conformability
