import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row2859 : Erdos1011Row := ⟨[(27, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2860 : Erdos1011Row := ⟨[(56, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2861 : Erdos1011Row := ⟨[(57, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2862 : Erdos1011Row := ⟨[(67, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2863 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk80 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row2859,n41SharedS10A6L5StarR255J229T4Kind0Row2860,n41SharedS10A6L5StarR255J229T4Kind0Row2861,n41SharedS10A6L5StarR255J229T4Kind0Row2862,n41SharedS10A6L5StarR255J229T4Kind0Row2863]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk80_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk80 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [2859, 2860, 2861, 2862, 2863] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk80_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk80, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk80_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2859_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2859 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk80_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2859_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2860_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2860 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2860_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2861_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2861 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2861_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2862_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2862 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2862_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2863_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2863 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2863_sub
end ProofLab.Erdos1011N41
