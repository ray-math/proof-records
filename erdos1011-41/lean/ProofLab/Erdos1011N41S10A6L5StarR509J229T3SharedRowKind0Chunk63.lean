import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2333 : Erdos1011Row := ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2336 : Erdos1011Row := ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2337 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2341 : Erdos1011Row := ⟨[(58, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2343 : Erdos1011Row := ⟨[(78, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2347 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2348 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2349 : Erdos1011Row := ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2352 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2354 : Erdos1011Row := ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2359 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk63 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row2332,n41SharedS10A6L5StarR509J229T3Kind0Row2333,n41SharedS10A6L5StarR509J229T3Kind0Row2336,n41SharedS10A6L5StarR509J229T3Kind0Row2337,n41SharedS10A6L5StarR509J229T3Kind0Row2341,n41SharedS10A6L5StarR509J229T3Kind0Row2343,n41SharedS10A6L5StarR509J229T3Kind0Row2347,n41SharedS10A6L5StarR509J229T3Kind0Row2348,n41SharedS10A6L5StarR509J229T3Kind0Row2349,n41SharedS10A6L5StarR509J229T3Kind0Row2352,n41SharedS10A6L5StarR509J229T3Kind0Row2354,n41SharedS10A6L5StarR509J229T3Kind0Row2359]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk63_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk63 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [2332, 2333, 2336, 2337, 2341, 2343, 2347, 2348, 2349, 2352, 2354, 2359] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk63, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk63_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2332_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2332 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2332_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2333_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2333 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2333_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2336_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2336 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2336_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2337_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2337 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2337_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2341_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2341 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2341_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2343_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2343 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2343_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2347_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2347 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2347_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2348_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2348 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2348_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2349_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2349 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2349_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2352_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2352 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2352_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2354_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2354 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2354_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2359_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2359 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2359_sub
end ProofLab.Erdos1011N41
