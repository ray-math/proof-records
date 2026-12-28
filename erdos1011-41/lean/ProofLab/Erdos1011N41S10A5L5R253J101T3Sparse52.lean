import ProofLab.Erdos1011N41S10A5L5R253J101T3SharedRowKind0Chunk48
import ProofLab.Erdos1011N41S10A5L5R253J101T3SharedRowKind0Chunk49
import ProofLab.Erdos1011N41S10A5L5R253J101T3SharedRowKind0Chunk77
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t3_sparse52 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1348,n41SharedS10A5L5R253J101T3Kind0Row1356,n41SharedS10A5L5R253J101T3Kind0Row1357,n41SharedS10A5L5R253J101T3Kind0Row1358,n41SharedS10A5L5R253J101T3Kind0Row1989,n41SharedS10A5L5R253J101T3Kind0Row1991,n41SharedS10A5L5R253J101T3Kind0Row1993]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t3_sparse52_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t3_sparse52, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  exact (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1348_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1356_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1357_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1358_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1989_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1991_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R253J101T3Kind0Row1993_sub, (List.nil_subset _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
#print axioms erdos1011LP_n41_s10a5l5_R253J101t3_sparse52_subset
end ProofLab.Erdos1011N41
