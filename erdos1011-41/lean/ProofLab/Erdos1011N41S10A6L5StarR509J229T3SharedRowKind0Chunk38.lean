import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row1351 : Erdos1011Row := ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1352 : Erdos1011Row := ⟨[(46, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1359 : Erdos1011Row := ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1360 : Erdos1011Row := ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1362 : Erdos1011Row := ⟨[(45, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1363 : Erdos1011Row := ⟨[(46, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1373 : Erdos1011Row := ⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1374 : Erdos1011Row := ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1386 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1401 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1405 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1408 : Erdos1011Row := ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk38 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row1351,n41SharedS10A6L5StarR509J229T3Kind0Row1352,n41SharedS10A6L5StarR509J229T3Kind0Row1359,n41SharedS10A6L5StarR509J229T3Kind0Row1360,n41SharedS10A6L5StarR509J229T3Kind0Row1362,n41SharedS10A6L5StarR509J229T3Kind0Row1363,n41SharedS10A6L5StarR509J229T3Kind0Row1373,n41SharedS10A6L5StarR509J229T3Kind0Row1374,n41SharedS10A6L5StarR509J229T3Kind0Row1386,n41SharedS10A6L5StarR509J229T3Kind0Row1401,n41SharedS10A6L5StarR509J229T3Kind0Row1405,n41SharedS10A6L5StarR509J229T3Kind0Row1408]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk38_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [1351, 1352, 1359, 1360, 1362, 1363, 1373, 1374, 1386, 1401, 1405, 1408] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk38, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk38_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1351_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1351 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1351_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1352_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1352 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1352_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1359_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1359 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1359_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1360_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1360 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1360_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1362_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1362 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1362_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1363_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1363 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1363_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1373_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1373 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1373_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1374_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1374 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1374_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1386_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1386 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1386_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1401_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1401 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1401_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1405_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1405 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1405_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1408_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1408 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1408_sub
end ProofLab.Erdos1011N41
