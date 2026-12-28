import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1388 : Erdos1011Row := ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1396 : Erdos1011Row := ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1398 : Erdos1011Row := ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1399 : Erdos1011Row := ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1400 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1401 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1402 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1403 : Erdos1011Row := ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1405 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1407 : Erdos1011Row := ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1408 : Erdos1011Row := ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1410 : Erdos1011Row := ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk48 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1388,n41SharedS10A6L5StarR255J229T3Kind0Row1396,n41SharedS10A6L5StarR255J229T3Kind0Row1398,n41SharedS10A6L5StarR255J229T3Kind0Row1399,n41SharedS10A6L5StarR255J229T3Kind0Row1400,n41SharedS10A6L5StarR255J229T3Kind0Row1401,n41SharedS10A6L5StarR255J229T3Kind0Row1402,n41SharedS10A6L5StarR255J229T3Kind0Row1403,n41SharedS10A6L5StarR255J229T3Kind0Row1405,n41SharedS10A6L5StarR255J229T3Kind0Row1407,n41SharedS10A6L5StarR255J229T3Kind0Row1408,n41SharedS10A6L5StarR255J229T3Kind0Row1410]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk48_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1388, 1396, 1398, 1399, 1400, 1401, 1402, 1403, 1405, 1407, 1408, 1410] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk48, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk48_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1388_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1388 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1388_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1396_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1396 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1396_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1398_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1398 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1398_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1399_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1399 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1399_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1400_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1400 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1400_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1401_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1401 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1401_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1402_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1402 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1402_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1403_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1403 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1403_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1405_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1405 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1405_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1407_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1407 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1407_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1408_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1408 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1408_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1410_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1410 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1410_sub
end ProofLab.Erdos1011N41
