import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind1Row55 : Erdos1011Row := ⟨[(1400, (1 : Int)), (376, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind1Chunk0 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind1Row55]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind1Chunk0_eq : n41SharedS10A5L5R127J101T5Kind1Chunk0 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [55] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind1Chunk0_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind1Chunk0, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind1Chunk0_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind1Row55_sub : n41SharedS10A5L5R127J101T5Kind1Row55 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind1Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind1Row55_sub
end ProofLab.Erdos1011N41
