import ProofLab.Erdos1011N41S10A5L5R127J101T4SharedRowKind0Chunk46
import ProofLab.Erdos1011N41S10A5L5R127J101T4SharedRowKind0Chunk59
import ProofLab.Erdos1011N41S10A5L5R127J101T4SharedRowKind0Chunk73
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t4_sparse359 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1093,n41SharedS10A5L5R127J101T4Kind0Row1353,n41SharedS10A5L5R127J101T4Kind0Row1355,n41SharedS10A5L5R127J101T4Kind0Row1357,n41SharedS10A5L5R127J101T4Kind0Row1660,n41SharedS10A5L5R127J101T4Kind0Row1662,n41SharedS10A5L5R127J101T4Kind0Row1664]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t4_sparse359_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t4_sparse359, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  exact (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1093_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1353_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1355_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1357_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1660_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1662_sub, (List.cons_subset.mpr ⟨n41SharedS10A5L5R127J101T4Kind0Row1664_sub, (List.nil_subset _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
#print axioms erdos1011LP_n41_s10a5l5_R127J101t4_sparse359_subset
end ProofLab.Erdos1011N41
