import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2863 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk100 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2863]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk100_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk100 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2863] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk100_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk100, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk100_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2863_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2863 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk100_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2863_sub
end ProofLab.Erdos1011N41
